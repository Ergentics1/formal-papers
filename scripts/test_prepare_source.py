#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Unit tests for `prepare_source.py` and `formalization.yaml` v0.4 intake."""

from __future__ import annotations

import copy
import email.message
import gzip
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest import mock
import urllib.error
import xml.etree.ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parent))
import formalization_yaml as fy  # noqa: E402
import prepare_source  # noqa: E402

SAMPLE_ARXIV_RAW_CC_BY = """\
<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
  <GetRecord><record>
    <header><identifier>oai:arXiv.org:2501.00102</identifier><datestamp>2025-01-10</datestamp></header>
    <metadata><arXivRaw xmlns="http://arxiv.org/OAI/arXivRaw/">
      <id>2501.00102</id>
      <version version="v1"><date>Wed, 08 Jan 2025 21:37:05 GMT</date><size>10kb</size></version>
      <version version="v2"><date>Fri, 10 Jan 2025 14:00:00 GMT</date><size>11kb</size></version>
      <title>Polynomially growing composite sequences</title>
      <authors>Dan Ismailescu and Yunkyu James Lee</authors>
      <categories>math.NT math.CO</categories>
      <license>http://creativecommons.org/licenses/by/4.0/</license>
    </arXivRaw></metadata>
  </record></GetRecord>
</OAI-PMH>
"""

SAMPLE_ARXIV_RAW_PRE2004 = """\
<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
  <GetRecord><record>
    <header><identifier>oai:arXiv.org:math/0201001</identifier></header>
    <metadata><arXivRaw xmlns="http://arxiv.org/OAI/arXivRaw/">
      <id>math/0201001</id>
      <version version="v1"><date>Mon, 31 Dec 2001 21:39:53 GMT</date><size>20kb</size></version>
      <title>Operator-valued distributions</title>
      <authors>Alexandru Nica</authors>
      <categories>math.OA math.PR</categories>
    </arXivRaw></metadata>
  </record></GetRecord>
</OAI-PMH>
"""


def _make_targz(files: dict[str, str | bytes]) -> bytes:
  buf = io.BytesIO()
  with tarfile.open(mode="w:gz", fileobj=buf) as tf:
    for name, content in files.items():
      data = content.encode("utf-8") if isinstance(content, str) else content
      ti = tarfile.TarInfo(name=name)
      ti.size = len(data)
      tf.addfile(ti, io.BytesIO(data))
  return buf.getvalue()


def _run_main(argv: list[str], *, meta=None, bundle=None) -> tuple[int, str]:
  out = io.StringIO()
  patches = [mock.patch("sys.stdout", out), mock.patch("sys.stderr", io.StringIO())]
  if meta is not None:
    patches.append(mock.patch.object(prepare_source, "fetch_arxiv_metadata", return_value=meta))
  if bundle is not None:
    kw = {"side_effect": bundle} if callable(bundle) or isinstance(bundle, BaseException) else {"return_value": bundle}
    patches.append(mock.patch.object(prepare_source, "download_arxiv_eprint", **kw))
  with patches[0]:
    for p in patches[1:]:
      p.start()
    try:
      rc = prepare_source.main(argv)
    finally:
      for p in reversed(patches[1:]):
        p.stop()
  return rc, out.getvalue()


def _meta(
    arxiv_id: str = "2501.00102",
    title: str = "Composite Sequences",
    authors: str = "D. Ismailescu",
    categories: tuple[str, ...] = ("math.NT",),
    license_url: str = "http://creativecommons.org/licenses/by/4.0/",
    submitted_date: str | None = None,
    updated_date: str | None = None,
    latest_version: str = "v1",
    **kw,
) -> prepare_source.ArxivMetadata:
  if submitted_date is None or updated_date is None:
    ym = f"20{arxiv_id[:2]}-{arxiv_id[2:4]}" if len(arxiv_id) >= 4 and arxiv_id[:4].isdigit() else "2025-01"
    submitted_date = submitted_date if submitted_date is not None else f"{ym}-08"
    updated_date = updated_date if updated_date is not None else f"{ym}-10"
  return prepare_source.ArxivMetadata(
      arxiv_id=arxiv_id, title=title, authors=authors, categories=categories,
      license_url=license_url, submitted_date=submitted_date, updated_date=updated_date,
      latest_version=latest_version, **kw,
  )


class PrepareSourceLicenseTest(unittest.TestCase):

  def test_validate_license_policy_nc_arr_and_pre1931_pd(self) -> None:
    for url in (
        "http://arxiv.org/licenses/nonexclusive-distrib/1.0/",
        "https://arxiv.org/licenses/assumed-1991-2003/",
        "https://creativecommons.org/publicdomain/zero/1.0/",
        "http://creativecommons.org/licenses/by/4.0/",
        "https://creativecommons.org/licenses/by-sa/4.0/",
        "http://creativecommons.org/licenses/by-nd/4.0/",
        "https://creativecommons.org/licenses/by-nd/3.0/",
    ):
      self.assertEqual(prepare_source.validate_arxiv_license(url, "2501.00102"), url)

    for bad in (
        "http://creativecommons.org/licenses/by-nc/4.0/",
        "https://creativecommons.org/licenses/by-nc-sa/4.0/",
        "http://creativecommons.org/licenses/by-nc-nd/4.0/",
        "https://creativecommons.org/licenses/by-nc-sa/3.0/",
        "LicenseRef-AllRightsReserved",
        "All Rights Reserved",
        "https://example.org/licenses/proprietary",
        "",
    ):
      with self.assertRaises(prepare_source.DisallowedLicenseError, msg=bad):
        prepare_source.validate_arxiv_license(bad, "2301.01857")

    # Pre-1931 public domain requires non-arXiv + explicit integer year <= 1930.
    self.assertEqual(
        prepare_source.validate_arxiv_license(
            "LicenseRef-PublicDomain", "hilbert-1900", year=1900, source_category="journals", has_arxiv=False
        ),
        "LicenseRef-PublicDomain",
    )
    for kw in (
        {"arxiv_id": "2501.00102", "year": 1900, "source_category": "arxiv"},
        {"arxiv_id": "noether-1935", "year": 1935, "source_category": "journals", "has_arxiv": False},
        {"arxiv_id": "noether-none", "year": None, "source_category": "journals", "has_arxiv": False},
        {"arxiv_id": "noether-bool", "year": True, "source_category": "journals", "has_arxiv": False},
    ):
      aid = kw.pop("arxiv_id")
      with self.assertRaises(prepare_source.DisallowedLicenseError):
        prepare_source.validate_arxiv_license("LicenseRef-PublicDomain", aid, **kw)  # type: ignore[arg-type]

    self.assertEqual(
        prepare_source.classify_license_redistribution("http://creativecommons.org/licenses/by/4.0/"),
        "redistributable",
    )
    self.assertEqual(
        prepare_source.classify_license_redistribution("http://arxiv.org/licenses/nonexclusive-distrib/1.0/"),
        "link_only",
    )

  def test_parse_arxiv_raw_record_and_pre2004_assumed_license(self) -> None:
    rec = ET.fromstring(SAMPLE_ARXIV_RAW_CC_BY).find(".//oai:record", prepare_source.OAI_NS)
    assert rec is not None
    meta = prepare_source.parse_arxiv_raw_record(rec)
    assert meta is not None
    self.assertEqual((meta.arxiv_id, meta.submitted_date, meta.updated_date, meta.latest_version),
                     ("2501.00102", "2025-01-08", "2025-01-10", "v2"))
    self.assertEqual(meta.categories, ("math.NT", "math.CO"))

    rec_old = ET.fromstring(SAMPLE_ARXIV_RAW_PRE2004).find(".//oai:record", prepare_source.OAI_NS)
    assert rec_old is not None
    meta_old = prepare_source.parse_arxiv_raw_record(rec_old)
    assert meta_old is not None
    self.assertEqual(meta_old.submitted_date, "2001-12-31")
    self.assertEqual(meta_old.license_url, prepare_source.ASSUMED_PRE_2004_LICENSE_URL)
    self.assertEqual(prepare_source._parse_rfc2822_to_iso_date("not-a-valid-date"), "")

  def test_main_rejects_nc_and_stages_allowed_paper(self) -> None:
    nc = _meta("2301.01857", license_url="http://creativecommons.org/licenses/by-nc-sa/4.0/")
    with tempfile.TemporaryDirectory() as tmp:
      with mock.patch.object(prepare_source, "download_arxiv_eprint") as mock_dl:
        rc, _ = _run_main(["--repo-root", tmp, "--arxiv", "2301.01857"], meta=nc)
      self.assertEqual(rc, 2)
      mock_dl.assert_not_called()
      self.assertFalse((Path(tmp) / "source/Papers/arxiv-2301.01857").exists())

      tex_gz = gzip.compress(b"\\documentclass{article}\\begin{document}Theorem 1.\\end{document}")
      rc_ok, out = _run_main(["--repo-root", tmp, "--arxiv", "2501.00102"], meta=_meta(), bundle=tex_gz)
      self.assertEqual(rc_ok, 0)
      m = json.loads(out)
      self.assertEqual(m["license"], "http://creativecommons.org/licenses/by/4.0/")
      self.assertEqual((m["license_redistribution"], m["license_spdx"], m["submitted_date"]),
                       ("redistributable", "CC-BY-4.0", "2025-01-08"))
      self.assertEqual(m["formalization_yaml"], "Papers/arxiv-2501.00102/formalization.yaml")
      self.assertEqual(m["authors_list"], ["D. Ismailescu"])
      self.assertTrue((Path(tmp) / m["formalization_yaml"]).is_file())

      # Single-file `.gz` with RFC 1952 `FNAME` header preserves original `.tex` filename
      # (instead of renaming to `main.tex`) and writes verified `.arxiv_version`.
      named_buf = io.BytesIO()
      with gzip.GzipFile(filename="anafunctors2short.tex", mode="wb", fileobj=named_buf, mtime=0) as gzf:
        gzf.write(b"\\documentclass{article}\\begin{document}Theorem 1.\\end{document}")
      rc_nm, out_nm = _run_main(
          ["--repo-root", tmp, "--arxiv", "1402.7108"],
          meta=_meta("1402.7108", latest_version="v4"), bundle=named_buf.getvalue(),
      )
      self.assertEqual(rc_nm, 0)
      mn = json.loads(out_nm)
      self.assertEqual(mn["main_tex"], "source/Papers/arxiv-1402.7108/anafunctors2short.tex")
      self.assertEqual(mn["tex_files"], ["source/Papers/arxiv-1402.7108/anafunctors2short.tex"])
      self.assertFalse((Path(tmp) / "source/Papers/arxiv-1402.7108/main.tex").exists())
      self.assertEqual(
          (Path(tmp) / "source/Papers/arxiv-1402.7108/.arxiv_version").read_text(encoding="utf-8").strip(),
          "v4",
      )
      # Path traversal in gzip `FNAME` is reduced to safe basename; stem without ext gets `.tex`.
      trav_buf = io.BytesIO()
      with gzip.GzipFile(filename="../../evil/paper", mode="wb", fileobj=trav_buf, mtime=0) as gzf:
        gzf.write(b"\\documentclass{article}\\begin{document}Lemma.\\end{document}")
      self.assertEqual(prepare_source.extract_gzip_original_filename(trav_buf.getvalue()), "paper")
      written_t, _ = prepare_source.unpack_bytes_bundle(
          trav_buf.getvalue(), Path(tmp) / "trav_src", Path(tmp) / "trav_int"
      )
      self.assertEqual(written_t, ["paper.tex"])

      # Sparse dates normalize to null in manifest.
      rc_sp, out_sp = _run_main(
          ["--repo-root", tmp, "--arxiv", "2501.04852"],
          meta=_meta("2501.04852", submitted_date="", updated_date=""), bundle=tex_gz,
      )
      self.assertEqual(rc_sp, 0)
      ms = json.loads(out_sp)
      self.assertIsNone(ms["submitted_date"])
      self.assertIsNone(ms["updated_date"])

  def test_abs_license_fallback_and_slug_inference(self) -> None:
    with mock.patch.object(prepare_source, "_http_get_bytes", side_effect=urllib.error.URLError("down")):
      self.assertEqual(prepare_source.fetch_abs_license_fallback("2501.00102"), "")
    no_link = b'<div class="abs-license">Copyright 2025</div><a href="http://creativecommons.org/licenses/by/4.0/">CC</a>'
    with mock.patch.object(prepare_source, "_http_get_bytes", return_value=no_link):
      self.assertEqual(prepare_source.fetch_abs_license_fallback("2501.00102"), "")
    valid = b'<div class="abs-license">License: <a href="http://creativecommons.org/licenses/by/4.0/">CC BY</a></div>'
    with mock.patch.object(prepare_source, "_http_get_bytes", return_value=valid):
      self.assertEqual(prepare_source.fetch_abs_license_fallback("2501.00102"), "http://creativecommons.org/licenses/by/4.0/")

    self.assertEqual(fy.infer_arxiv_id_from_slug("arxiv-math.PR-0201001"), "math.PR/0201001")
    self.assertEqual(fy.infer_arxiv_id_from_slug("arxiv-hep-th-9901001"), "hep-th/9901001")
    self.assertEqual(fy.infer_arxiv_id_from_slug("custom-local-slug"), "")

  def test_failed_download_blocks_spoofing_and_custom_slug_reinspect(self) -> None:
    arx_meta = _meta(license_url="http://arxiv.org/licenses/nonexclusive-distrib/1.0/")
    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      with self.assertRaisesRegex(RuntimeError, "download failed"):
        _run_main(["--repo-root", tmp, "--arxiv", "2501.00102"], meta=arx_meta, bundle=RuntimeError("download failed"))
      self.assertFalse((root / "source/Papers/arxiv-2501.00102").exists())
      self.assertFalse((root / "Papers/arxiv-2501.00102").exists())

      spoof_tar = _make_targz({
          "formalization.yaml": 'version: "v0.4"\n',
          "00README.json": '{"sources": []}\n',
          "main.tex": "\\documentclass{article}\\begin{document}Theorem.\\end{document}",
      })
      rc, _ = _run_main(["--repo-root", tmp, "--arxiv", "2501.00102"], meta=arx_meta, bundle=spoof_tar)
      self.assertEqual(rc, 0)
      for forbidden in ("formalization.yaml", "00README.json"):
        self.assertFalse((root / "source/Papers/arxiv-2501.00102" / forbidden).exists())
      saved = fy.load_formalization_yaml_file(root / "Papers/arxiv-2501.00102/formalization.yaml")
      self.assertEqual(saved["sources"][0]["license"], "LicenseRef-arXiv-nonexclusive-distrib-1.0")
      self.assertEqual(saved["sources"][0]["license_url"], "https://arxiv.org/licenses/nonexclusive-distrib/1.0/")

      # Custom slug caches arXiv ID and reloads cleanly.
      rc1, _ = _run_main(["--repo-root", tmp, "--arxiv", "2501.00102", "--slug", "my-custom-slug"],
                         meta=_meta(), bundle=spoof_tar)
      rc2, out2 = _run_main(["--repo-root", tmp, "--slug", "my-custom-slug"])
      self.assertEqual((rc1, rc2), (0, 0))
      m2 = json.loads(out2)
      self.assertEqual((m2["arxiv_id"], m2["license_spdx"]), ("2501.00102", "CC-BY-4.0"))

  def test_version_pin_warning_post_end_tail_and_stale_refresh(self) -> None:
    v3 = _meta("2407.14091", "Example Pin Paper", "A. Author", ("math.AG",),
               submitted_date="2024-07-19", updated_date="2024-09-12", latest_version="v3")
    tex = (
        "\\documentclass{article}\n\\title{Example Pin Paper}\n\\begin{document}\n"
        "\\begin{theorem}Compiled.\\end{theorem}\n% \\end{document}\n"
        "\\begin{verbatim}\n\\end{document}\n\\end{verbatim}\n\\end{document}\n"
        "% trailing comment\n\\section{Uncompiled Scratch}\n\\begin{theorem}Draft.\\end{theorem}\n"
    ).encode("utf-8")
    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      rc, out = _run_main(["--repo-root", tmp, "--arxiv", "2407.14091v1"], meta=v3, bundle=gzip.compress(tex))
      self.assertEqual(rc, 0)
      m = json.loads(out)
      self.assertEqual((m["arxiv_id"], m["staged_version"], m["latest_version"]), ("2407.14091", "v1", "v3"))
      self.assertIn("2407.14091v1", m["version_warning"])
      self.assertEqual(m["uncompiled_post_end_document"], [{
          "file": "source/Papers/arxiv-2407.14091/main.tex", "end_document_line": 9, "trailing_noncomment_lines": 2,
      }])
      rc2, out2 = _run_main(["--repo-root", tmp, "--slug", "arxiv-2407.14091"], meta=v3)
      self.assertEqual((rc2, json.loads(out2)["staged_version"]), (0, "v1"))

      # Stale v1 -> v2 auto-refresh preserves curated fields.
      v1_b = _make_targz({"old.tex": "\\documentclass{article}\\begin{document}v1\\end{document}\n"})
      v2_b = _make_targz({"new.tex": "\\documentclass{article}\\begin{document}v2\\end{document}\n"})
      m_v2 = _meta("2512.23946", latest_version="v2")
      dl = lambda fid: v1_b if fid.endswith("v1") else v2_b
      self.assertEqual(_run_main(["--repo-root", tmp, "--arxiv", "2512.23946v1"], meta=m_v2, bundle=dl)[0], 0)
      fyaml = root / "Papers/arxiv-2512.23946/formalization.yaml"
      doc = fy.load_formalization_yaml_file(fyaml)
      doc["sources"][0]["language"] = "en"
      fyaml.write_text(fy.dump_formalization_yaml(doc), encoding="utf-8")

      rc_r, out_r = _run_main(["--repo-root", tmp, "--arxiv", "2512.23946"], meta=m_v2, bundle=dl)
      self.assertEqual(rc_r, 0)
      mr = json.loads(out_r)
      self.assertEqual((mr["staged_version"], mr["refreshed_from_version"]), ("v2", "v1"))
      self.assertFalse((root / "source/Papers/arxiv-2512.23946/old.tex").exists())
      self.assertTrue((root / "source/Papers/arxiv-2512.23946/new.tex").is_file())
      after = fy.load_formalization_yaml_file(fyaml)
      self.assertEqual((after["sources"][0]["arxiv_version"], after["sources"][0]["language"]), ("v2", "en"))

    self.assertIsNone(prepare_source.find_post_end_document_tail("\\begin{document}\nHi.\n\\end{document}\n% c\n\\endinput\n"))

  def test_offline_no_push_standalone_dot_source_and_stdin(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = Path(tmp)
      (repo / "source/Papers/arxiv-1811.09947").mkdir(parents=True)
      (repo / "source/Papers/arxiv-1811.09947/main.tex").write_text(
          "\\documentclass{article}\\begin{document}Thm.\\end{document}\n", encoding="utf-8"
      )
      rec = fy.build_formalization_record(
          slug="arxiv-1811.09947", title="On Arithmetic Progressions in Symmetric Sets",
          authors=["Jan Hazla"], raw_license="CC-BY-4.0", source_category="arxiv",
          arxiv_id="1811.09947", arxiv_version="v3",
          submitted_date="2018-11-24", updated_date="2020-09-18",
          doi="10.37236/9242",
      )
      fyaml = repo / "Papers/arxiv-1811.09947/formalization.yaml"
      fyaml.parent.mkdir(parents=True)
      fyaml.write_text(fy.dump_formalization_yaml(rec), encoding="utf-8")

      work = repo / "period_repo/2018/arxiv/1811.09947"
      (work / ".source").mkdir(parents=True)
      (work / ".source/main.tex").write_text(
          "\\documentclass{article}\\title{Symmetric Sets}\\begin{document}Thm.\\end{document}\n", encoding="utf-8"
      )
      (work / "formalization.yaml").write_text(fy.dump_formalization_yaml(rec), encoding="utf-8")

      (repo / "source/Papers/arxiv-2401.99999").mkdir(parents=True)
      (repo / "source/Papers/arxiv-2401.99999/main.tex").write_text(
          "\\documentclass{article}\\begin{document}Thm.\\end{document}\n", encoding="utf-8"
      )

      with (
          mock.patch.dict("os.environ", {"FORMAL_PAPERS_NO_PUSH": "1"}),
          mock.patch.object(prepare_source, "fetch_arxiv_metadata", side_effect=AssertionError("network")),
      ):
        rc, out = _run_main(["--repo-root", tmp, "--slug", "arxiv-1811.09947"])
        self.assertEqual(rc, 0)
        m = json.loads(out)
        self.assertTrue(m["offline"])
        self.assertEqual(m["license_attribution"]["spdx"], "CC-BY-4.0")
        self.assertTrue(all(len(ln) <= 100 for ln in m["lean_attribution_header"].splitlines()))
        self.assertIn("See README.md.", m["lean_attribution_header"])
        self.assertNotIn("See Papers/", m["lean_attribution_header"])
        self.assertIn("## Source & Attribution", m["readme_attribution_markdown"])

        rc_w, out_w = _run_main(["--repo-root", str(work)])
        wm = json.loads(out_w)
        self.assertEqual((rc_w, wm["slug"], wm["source_dir"], wm["formalization_yaml"]),
                         (0, "arxiv-1811.09947", ".source", "formalization.yaml"))
        self.assertIn("See README.md.", wm["lean_attribution_header"])

        rc_s, out_s = _run_main(["--out-dir", str(work / ".source")])
        self.assertEqual((rc_s, json.loads(out_s)["license_spdx"]), (0, "CC-BY-4.0"))

        rc_p, out_p = _run_main(["--repo-root", str(work), "--print-attribution"])
        self.assertEqual(rc_p, 0)
        self.assertIn("Source paper attribution (adapted work):", out_p)
        self.assertIn("Paste near the top of README.md:", out_p)

        rc_n, out_n = _run_main(["--repo-root", tmp, "--slug", "arxiv-2401.99999"])
        self.assertEqual((rc_n, json.loads(out_n)["license"]), (0, None))

      # Online `--out-dir <work>/.source` staging + `--stdin --wrap-tex` + local `--input` with env license.
      out_src = repo / "staged_work/.source"
      tex_gz = gzip.compress(b"\\documentclass{article}\\begin{document}Theorem.\\end{document}")
      rc_o, out_o = _run_main(
          ["--arxiv", "2601.00042", "--out-dir", str(out_src)],
          meta=_meta("2601.00042", "Standalone Work", "Ada Lovelace", latest_version="v1"), bundle=tex_gz,
      )
      self.assertEqual((rc_o, json.loads(out_o)["formalization_yaml"]), (0, "formalization.yaml"))
      self.assertTrue((out_src / "main.tex").is_file())

      with mock.patch("sys.stdin", io.StringIO("Every prime $p > 2$ is odd.")):
        rc_in, _ = _run_main(["--repo-root", tmp, "--stdin", "--wrap-tex", "--title", "Odd Primes"])
      self.assertEqual(rc_in, 0)
      self.assertIn("\\documentclass", (repo / "source/Papers/Odd-Primes/main.tex").read_text(encoding="utf-8"))

      local_tex = repo / "serre.tex"
      local_tex.write_text("\\documentclass{article}\\begin{document}Thm.\\end{document}\n", encoding="utf-8")
      with mock.patch.dict("os.environ", {"FORMAL_PAPERS_SOURCE_LICENSE": "CC-BY-4.0"}):
        rc_loc, _ = _run_main([
            "--repo-root", tmp, "--input", str(local_tex), "--slug", "serre-1955-fac",
            "--title", "Faisceaux algébriques cohérents", "--author", "Jean-Pierre Serre",
            "--year", "1955", "--doi", "10.2307/1969915",
        ])
      self.assertEqual(rc_loc, 0)
      j_doc, j_errs = fy.validate_formalization_yaml_file(repo / "Papers/serre-1955-fac/formalization.yaml")
      self.assertEqual(j_errs, [])
      assert j_doc is not None
      self.assertEqual(j_doc["sources"][0]["id"], "doi:10.2307/1969915")
      self.assertEqual(j_doc["sources"][0]["license"], "CC-BY-4.0")

      # `FORMAL_PAPERS_SOURCE_LICENSE` also enables pre-1931 PD for local works and rejects NC/ARR.
      with mock.patch.dict("os.environ", {"FORMAL_PAPERS_SOURCE_LICENSE": "LicenseRef-PublicDomain"}):
        rc_pd, _ = _run_main([
            "--repo-root", tmp, "--input", str(local_tex), "--slug", "hilbert-1900",
            "--title", "Mathematische Probleme", "--author", "David Hilbert",
            "--year", "1900", "--doi", "10.1007/BF02419603",
        ])
      self.assertEqual(rc_pd, 0)
      with mock.patch.dict("os.environ", {"FORMAL_PAPERS_SOURCE_LICENSE": "CC-BY-NC-4.0"}):
        self.assertEqual(_run_main(["--repo-root", tmp, "--slug", "serre-1955-fac", "--offline"])[0], 2)

  def test_http_retry_and_license_attribution_copyright(self) -> None:
    hdrs = email.message.Message()
    hdrs["Retry-After"] = " 25 "
    http_429 = urllib.error.HTTPError("https://export.arxiv.org/oai2", 429, "Too Many Requests", hdrs, None)
    ok_resp = mock.MagicMock()
    ok_resp.__enter__.return_value.read.return_value = b"<ok/>"
    with mock.patch("urllib.request.urlopen", side_effect=[http_429, ok_resp]), mock.patch("time.sleep") as slp:
      self.assertEqual(prepare_source._http_get_bytes("https://export.arxiv.org/oai2", ("export.arxiv.org",), 1024), b"<ok/>")
    slp.assert_called_once_with(25.0)

    for url, exp in (
        ("http://creativecommons.org/licenses/by/4.0/", ("CC-BY-4.0", True, False, True)),
        ("https://creativecommons.org/licenses/by-sa/4.0/", ("CC-BY-SA-4.0", True, True, False)),
        ("http://creativecommons.org/publicdomain/zero/1.0/", ("CC0-1.0", False, False, True)),
        ("http://arxiv.org/licenses/nonexclusive-distrib/1.0/", ("LicenseRef-arXiv-nonexclusive-distrib-1.0", False, False, False)),
    ):
      d = prepare_source.describe_license_attribution(url)
      assert d is not None
      self.assertEqual((d["spdx"], d["requires_attribution"], d["requires_share_alike"], d["allows_apache_derivatives"]), exp)

    with tempfile.TemporaryDirectory() as tmp:
      tex = Path(tmp) / "main.tex"
      tex.write_text(
          "\\documentclass{article}\n% \\copyright ignored\n\\date{2025.\\ \\copyright{ A. Author, 2025}.}\n"
          "\\begin{document}\n\\begin{thebibliography}{1}\n\\bibitem{x} Springer \\copyright 2020.\n"
          "\\end{thebibliography}\n\\end{document}\n\\copyright 2099 Post-end.\n",
          encoding="utf-8",
      )
      self.assertIn("A. Author, 2025", prepare_source.extract_supplied_copyright([tex]) or "")
      bib = Path(tmp) / "bib.tex"
      bib.write_text("\\documentclass{article}\\begin{document}\n\\newblock Springer \\copyright 2021.\n\\end{document}\n", encoding="utf-8")
      self.assertIsNone(prepare_source.extract_supplied_copyright([bib]))


class FormalizationYamlV04Test(unittest.TestCase):
  """Unit tests for `formalization.yaml` (`v0.4`) codec, validator, and merge."""

  def test_all_17_canonical_licenses_normalize_and_export_policy(self) -> None:
    self.assertEqual(len(fy.CANONICAL_SOURCE_LICENSES), 17)
    cases = [
        ("http://creativecommons.org/licenses/by/4.0/", "CC-BY-4.0", True, True, False),
        ("https://creativecommons.org/licenses/by/4.0/legalcode", "CC-BY-4.0", True, True, False),
        ("http://creativecommons.org/licenses/by/3.0/", "CC-BY-3.0", True, True, False),
        ("https://creativecommons.org/publicdomain/zero/1.0/", "CC0-1.0", True, False, False),
        ("http://creativecommons.org/licenses/publicdomain/", "CC-PDDC", True, False, False),
        ("CC-PD", "CC-PDDC", True, False, False),
        ("https://creativecommons.org/publicdomain/mark/1.0/", "CC-PDM-1.0", True, False, False),
        ("Apache-2.0", "Apache-2.0", True, False, False),
        ("MIT", "MIT", True, False, False),
        ("PD", "LicenseRef-PublicDomain", True, False, False),
        ("https://creativecommons.org/licenses/by-sa/4.0/", "CC-BY-SA-4.0", False, True, True),
        ("http://creativecommons.org/licenses/by-sa/3.0/", "CC-BY-SA-3.0", False, True, True),
        ("http://creativecommons.org/licenses/by-nc/4.0/", "CC-BY-NC-4.0", False, True, False),
        ("http://creativecommons.org/licenses/by-nc-sa/4.0/", "CC-BY-NC-SA-4.0", False, True, True),
        ("http://creativecommons.org/licenses/by-nc-nd/4.0/", "CC-BY-NC-ND-4.0", False, True, False),
        ("http://creativecommons.org/licenses/by-nd/4.0/", "CC-BY-ND-4.0", False, True, False),
        ("http://arxiv.org/licenses/nonexclusive-distrib/1.0/", "LicenseRef-arXiv-nonexclusive-distrib-1.0", False, False, False),
        ("http://arxiv.org/licenses/assumed-1991-2003/", "LicenseRef-arXiv-assumed-1991-2003", False, False, False),
        ("ARR", "LicenseRef-AllRightsReserved", False, False, False),
    ]
    seen: set[str] = set()
    for raw, expected, apache_ok, req_attr, req_sa in cases:
      got = fy.normalize_license_to_v04(raw)
      seen.add(got)
      self.assertEqual((got, got in fy.APACHE2_EXPORT_ELIGIBLE_LICENSES, fy.requires_cc_attribution(got), fy.requires_cc_share_alike(got)),
                       (expected, apache_ok, req_attr, req_sa), raw)
    self.assertEqual(seen, set(fy.CANONICAL_SOURCE_LICENSES))
    self.assertEqual(fy.normalize_license_to_v04("", submitted_date="2001-05-12"), "LicenseRef-arXiv-assumed-1991-2003")
    with self.assertRaises(fy.FormalizationYamlError):
      fy.normalize_license_to_v04("GPL-3.0")
    with self.assertRaises(fy.FormalizationYamlError):
      fy.normalize_license_to_v04("CC-BY-4.0", license_url="https://creativecommons.org/licenses/by/3.0/")

  def test_stdlib_yaml_parser_parity_with_and_without_pyyaml(self) -> None:
    complex_yaml = (
        "# header comment\n---\nversion: \"v0.4\" # inline comment\nproject:\n"
        "  name: \"Papers.test-polyglot\"\n  description: >-\n    Formalization of Théorème 2.1\n    and Łojasiewicz inequalities.\n"
        "  authors: ['Google DeepMind', \"Formal Papers Team''s Bot\"]\n  license: \"Apache-2.0\"\nsources:\n"
        '  - title: "Quotes \\"A\\\\B\\", newline\\ntab\\t, hex \\u00e9 \\U0001D538"\n'
        '    authors: ["Paul Erdős", "Stanisław Łojasiewicz", "Андрей Колмогоров", "丘成桐", "望月拓郎"]\n'
        '    id: "doi:10.1007/s00222-025-01234-5"\n    type: article\n    source_category: journals\n'
        "    relationship: formalizes\n    author_endorsement: not-contacted\n    license: CC-BY-4.0\n"
        '    license_url: "https://creativecommons.org/licenses/by/4.0/"\n    year: 2025\n'
        '    url: "https://doi.org/10.1007/s00222-025-01234-5"\n    doi: "10.1007/s00222-025-01234-5"\n'
        '    language: "no"\n    note: |\n      Line one.\n      Line two.\n'
        "classification: {arxiv: [math.DG, math.AG], msc2020: ['53C55', '32Q15']}\n"
        'related_formalizations:\n  - {id: "formal-papers", relationship: "builds-on"}\n'
        'automation:\n  methods:\n    - {method: "autonomous", cost: {wall_time: 12.5, hardware: "API-only"}}\n'
        'status: {sorry_count: 0, sorry_in_definitions: 0}\nreview: {status: "agent-reviewed"}\n...\n'
    )
    default = fy.load_formalization_yaml(complex_yaml)
    self.assertEqual(fy.validate_formalization_yaml(default), [])
    emitted = fy.dump_formalization_yaml(default, validate=True, require_landed_clean=True)
    roundtrip = fy.load_formalization_yaml(emitted.encode("utf-8"))
    self.assertEqual(roundtrip, default)
    self.assertEqual(fy.load_formalization_yaml(emitted)["sources"][0]["language"], "no")
    for bad in ('version: "v0.4"\nversion: "v0.4"\n', 'project:\n\tname: "x"\n'):
      with self.assertRaises(fy.FormalizationYamlError):
        fy.load_formalization_yaml(bad)

  def test_validator_rejects_bad_fields_internal_keys_and_mojibake(self) -> None:
    base = fy.build_formalization_record(
        slug="arxiv-2502.00001",
        title="Théorème de Łojasiewicz sur SÃO PAULO, Änderung, Ångström, Теорема, 定理",
        authors=["Paul Erdős", "László Lovász", "Ольга Ладыженская", "丘成桐"],
        raw_license="CC-BY-4.0", arxiv_id="2502.00001", arxiv_version="v2",
        submitted_date="2025-02-01", updated_date="2025-02-10",
        doi="10.4007/annals.2025.201.1.1", venue="Annals of Mathematics",
        language="fr", arxiv_categories=("math.AG", "math.DG"), msc2020_codes=("14E30", "53C55"),
    )
    self.assertEqual(fy.validate_formalization_yaml(base), [])

    def _mut(field: str, val, needle: str) -> None:
      d = copy.deepcopy(base)
      d["sources"][0][field] = val
      self.assertTrue(any(needle in e for e in fy.validate_formalization_yaml(d)), (field, val))

    for v in ("Alice, Bob", [], ["Alice", ""], ["Alice", "  "]):
      _mut("authors", v, "authors")
    for v in (["Unknown"], ["TBD"], ["arXiv"], ["Anonymous"]):
      _mut("authors", v, "CC_BY_ATTRIBUTION_INCOMPLETE")
    for v in (True, False, "2025", -4001, 0, 2101):
      _mut("year", v, "year")
    for v in ("arXiv-1.0", "CC BY 4.0", "cc-by-4.0", "GPL-3.0", "http://creativecommons.org/licenses/by/4.0/", ""):
      _mut("license", v, "license")
    for v in ("arXiv:2502.00001", "2502.00001v2"):
      _mut("arxiv", v, ".arxiv:")
    _mut("mystery_field", "x", "UNKNOWN_FIELD")

    for bad_key in ("main_tex", "apache2_release_eligible", "internal_note", "unit_id", "worker_host", "tarball_path", "s3_key", "gcs_uri"):
      _mut(bad_key, "leak", "FORBIDDEN_INTERNAL_FIELD")
      d2 = copy.deepcopy(base)
      d2["alignment"] = {"meta": {bad_key: "leak"}}
      self.assertTrue(any("FORBIDDEN_INTERNAL_FIELD" in e for e in fy.validate_formalization_yaml(d2)), bad_key)

    for moji in ("PoincarÃ©", "HÃ¶lder", "KÃ¤hler", "GauÃŸ", "ErdÅ‘s", "authorâ€™s", "Ð¢ÐµÐ¾Ñ€ÐµÐ¼Ð°", "bad\ufffdchar"):
      _mut("title", moji, "MOJIBAKE_OR_BAD_ENCODING")

    dr = copy.deepcopy(base)
    dr["related_formalizations"] = [{"name": "mathlib4", "relationship": "builds-on"}]
    self.assertTrue(any("SCHEMA_V04" in e and "`id`" in e for e in fy.validate_formalization_yaml(dr)))

    for k, v in (("sorry_count", 1), ("sorry_in_definitions", 1), ("axioms", ["sorryAx"])):
      ds = copy.deepcopy(base)
      ds["status"][k] = v
      self.assertTrue(any(k in e for e in fy.validate_formalization_yaml(ds)))

    with tempfile.TemporaryDirectory() as td:
      p = Path(td) / "formalization.yaml"
      p.write_bytes(b'version: "v0.4"\n# \xff\xfe\n')
      self.assertTrue(any("Invalid UTF-8" in e for e in fy.validate_formalization_yaml_file(p)[1]))

  def test_vendor_macros_merge_and_unversioned_attribution(self) -> None:
    bundle = _make_targz({
        "main.tex": "\\documentclass{vendorcls}\\usepackage{vendorsty}\n\\begin{document}\\begin{theorem}T.\\end{theorem}\\end{document}\n",
        "vendorcls.cls": "% Copyright (c) 1999 Publisher. CC BY-NC-ND 4.0\n\\ProvidesClass{vendorcls}\n",
        "vendorsty.sty": "% LPPL 1.3c; All Rights Reserved on logo.\n\\ProvidesPackage{vendorsty}\n",
        "refs.bst": "% Non-commercial template\n",
    })
    cases = [
        ("2401.10001", "http://creativecommons.org/licenses/by/4.0/", "CC-BY-4.0"),
        ("1301.10002", "http://creativecommons.org/licenses/by/3.0/", "CC-BY-3.0"),
        ("2402.10003", "https://creativecommons.org/publicdomain/zero/1.0/", "CC0-1.0"),
        ("2403.10004", "http://arxiv.org/licenses/nonexclusive-distrib/1.0/", "LicenseRef-arXiv-nonexclusive-distrib-1.0"),
        ("0105.10005", "http://arxiv.org/licenses/assumed-1991-2003/", "LicenseRef-arXiv-assumed-1991-2003"),
        ("2404.10006", "https://creativecommons.org/licenses/by-sa/4.0/", "CC-BY-SA-4.0"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      for aid, lic_url, exp_spdx in cases:
        dt = "2001-05-10" if aid.startswith("01") else "2024-03-15"
        m = _meta(
            aid, "Sur les vari\\'et\\'es de K\\\"ahler",
            "Paul Erd\\H{o}s (Budapest), Stanis{\\l}aw {\\L}ojasiewicz, Андрей Колмогоров, and 丘成桐",
            ("math.DG", "math.CV"), lic_url, dt, dt, latest_version="v2",
            doi="10.1007/s00208-024-09999-1", journal_ref="Math. Ann. 390 (2024)",
        )
        self.assertEqual(_run_main(["--repo-root", tmp, "--arxiv", aid], meta=m, bundle=bundle)[0], 0)
        src_d = root / f"source/Papers/arxiv-{aid}"
        for kept in ("main.tex", "vendorcls.cls", "vendorsty.sty", "refs.bst"):
          self.assertTrue((src_d / kept).is_file())
        doc, errs = fy.validate_formalization_yaml_file(root / f"Papers/arxiv-{aid}/formalization.yaml")
        self.assertEqual(errs, [])
        assert doc is not None
        s0 = doc["sources"][0]
        self.assertEqual((s0["license"], s0["arxiv"], s0["arxiv_version"]), (exp_spdx, aid, "v2"))
        self.assertEqual(s0["authors"], ["Paul Erdős", "Stanisław Łojasiewicz", "Андрей Колмогоров", "丘成桐"])
        self.assertEqual(s0["title"], "Sur les variétés de Kähler")

      # Curated fields preserved on re-run without --force.
      fy_cur = root / "Papers/arxiv-2401.10001/formalization.yaml"
      cur = fy.load_formalization_yaml_file(fy_cur)
      cur["project"]["description"] = "Curated Kähler summary."
      cur["review"]["notes"] = "Dual-pass approved."
      fy_cur.write_text(fy.dump_formalization_yaml(cur), encoding="utf-8")
      self.assertEqual(_run_main(["--repo-root", tmp, "--slug", "arxiv-2401.10001"])[0], 0)
      merged = fy.load_formalization_yaml_file(fy_cur)
      self.assertEqual(merged["project"]["description"], "Curated Kähler summary.")
      self.assertEqual(merged["review"]["notes"], "Dual-pass approved.")

      # Pre-staged work without `arxiv_version` fails closed: never fabricates `v1` or unverified
      # `v4`, and refuses to persist an unversioned arXiv `formalization.yaml` (while accepting a
      # verified `.arxiv_version` marker).
      slug = "arxiv-2410.23196"
      (root / f"source/Papers/{slug}").mkdir(parents=True)
      (root / f"Papers/{slug}").mkdir(parents=True)
      (root / f"source/Papers/{slug}/main.tex").write_text("\\documentclass{article}\\begin{document}T.\\end{document}\n", encoding="utf-8")
      unver_rec = fy.build_formalization_record(
          slug=slug, title="Multi-Version Preprint", authors=["Carol Example"],
          raw_license="CC-BY-4.0", source_category="arxiv", arxiv_id="2410.23196",
          arxiv_version="v2", submitted_date="2024-10-30", updated_date="2025-05-01",
      )
      unver_yaml_txt = "\n".join(
          ln
          for ln in fy.dump_formalization_yaml(unver_rec).splitlines()
          if "arxiv_version:" not in ln
      ) + "\n"
      (root / f"Papers/{slug}/formalization.yaml").write_text(unver_yaml_txt, encoding="utf-8")
      rc_off, out_off = _run_main(["--repo-root", tmp, "--slug", slug, "--offline"])
      m_off = json.loads(out_off)
      self.assertEqual((rc_off, m_off["staged_version"], m_off["latest_version"]), (0, None, None))
      self.assertIn("arXiv:2410.23196,", m_off["lean_attribution_header"])
      self.assertNotIn("2410.23196v1", m_off["lean_attribution_header"])

      (root / f"Papers/{slug}/formalization.yaml").unlink()
      rc_on, _ = _run_main(["--repo-root", tmp, "--slug", slug], meta=_meta("2410.23196", latest_version="v4"))
      self.assertEqual(rc_on, 2)
      self.assertFalse((root / f"Papers/{slug}/formalization.yaml").exists())

      # Download without any resolvable version (neither explicit `vN` nor `latest_version`) fails closed.
      with mock.patch.object(prepare_source, "download_arxiv_eprint") as mock_unv_dl:
        rc_nov, _ = _run_main(
            ["--repo-root", tmp, "--arxiv", "2503.99999"],
            meta=_meta("2503.99999", latest_version=""),
        )
      self.assertEqual(rc_nov, 2)
      mock_unv_dl.assert_not_called()

      # With a verified `.arxiv_version` marker, pre-staged persistence records that exact version.
      (root / f"source/Papers/{slug}/.arxiv_version").write_text("v2\n", encoding="utf-8")
      rc_mk, out_mk = _run_main(["--repo-root", tmp, "--slug", slug], meta=_meta("2410.23196", latest_version="v4"))
      m_mk = json.loads(out_mk)
      self.assertEqual((rc_mk, m_mk["staged_version"], m_mk["latest_version"]), (0, "v2", "v4"))
      saved, s_errs = fy.validate_formalization_yaml_file(root / f"Papers/{slug}/formalization.yaml")
      self.assertEqual(s_errs, [])
      assert saved is not None
      self.assertEqual(saved["sources"][0]["arxiv_version"], "v2")

    self.assertEqual(
        fy.split_authors_to_list("Deligne, Pierre and Mumford, David and Tate, Jr., John"),
        ["Pierre Deligne", "David Mumford", "John Tate, Jr."],
    )


if __name__ == "__main__":
  unittest.main()
