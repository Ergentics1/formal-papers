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

"""Stages arXiv e-prints, local files, or stdin into `.source/` or `source/Papers/<slug>/`.

Supports standalone work packages (`<work_dir>/.source/` + `<work_dir>/formalization.yaml`),
explicit `--out-dir` targets, and monorepo `source/Papers/<slug>/` +
`Papers/<slug>/formalization.yaml`, with OAI-PMH license verification, canonical
`formalization.yaml` `v0.4` generation/merge, and CC BY/CC0 attribution rendering.
"""

from __future__ import annotations

import argparse
from collections.abc import Collection, Mapping, Sequence
import dataclasses
import email.utils
import gzip
import io
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import sys
import tarfile
import textwrap
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile

if str(Path(__file__).resolve().parent) not in sys.path:
  sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_source import lean_ident_segment  # noqa: E402
import formalization_yaml  # noqa: E402
from tex_outline import decode_tex_bytes  # noqa: E402

MAX_DOWNLOAD_BYTES = 128 * 1024 * 1024
MAX_MEMBER_BYTES = 32 * 1024 * 1024
MAX_METADATA_BYTES = 16 * 1024 * 1024
USER_AGENT = "FormalPapersPrep/1.0 (Lean4 formalization intake)"
FORMALIZATION_YAML_FILENAME = formalization_yaml.FORMALIZATION_YAML_FILENAME
BLOCKED_ARCHIVE_METADATA_LOWER = frozenset({"formalization.yaml", "00readme.json"})

ASSUMED_PRE_2004_CUTOFF = "2004-02-01"
ASSUMED_PRE_2004_LICENSE_URL = "http://arxiv.org/licenses/assumed-1991-2003/"
OAI_PMH_ENDPOINTS = ("https://oaipmh.arxiv.org/oai", "https://export.arxiv.org/oai2")
OAI_NS = {"oai": "http://www.openarchives.org/OAI/2.0/", "arXivRaw": "http://arxiv.org/OAI/arXivRaw/"}
RETRYABLE_HTTP_CODES = frozenset({429, 500, 502, 503, 504})

_ARXIV_BASE_RE = re.compile(r"^(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Za-z]{2})?/\d{7})$")
_VERBATIM_LIKE_ENVS = ("verbatim", "verbatim*", "lstlisting", "minted", "comment")
_END_DOCUMENT_RE = re.compile(r"\\end\s*\{\s*document\s*\}")
_BEGIN_DOCUMENT_RE = re.compile(r"\\begin\s*\{\s*document\s*\}")
NON_COMMERCIAL_LICENSE_RE = re.compile(r"(?:^|/|\b)by-nc(?:-|/|$)", re.IGNORECASE)
SUPPLIED_COPYRIGHT_LINE_RE = re.compile(
    r"(?:\\Copyright\{[^}]+\}|\\def\\copyrightholders\{[^}]+\}"
    r"|\\copyright\s*\{?[^}\n]{3,120}\}?|Copyright\s*(?:©|\(c\))\s*\d{4}[^\n]{0,120})",
    re.IGNORECASE,
)
ABS_LICENSE_HREF_RE = re.compile(
    r'<div[^>]*class=["\'][^"\']*\babs-license\b[^"\']*["\'][^>]*>'
    r'(?:(?!</div>).)*?<a[^>]*href=["\']([^"\']+)["\']',
    re.IGNORECASE | re.DOTALL,
)

TEX_SOURCE_EXTS = frozenset({".tex", ".sty", ".cls", ".bib", ".bbl", ".bst", ".def", ".ltx"})
BINARY_OR_NOTE_EXTS = frozenset({
    ".pdf", ".png", ".jpg", ".jpeg", ".webp", ".gif", ".tif", ".tiff",
    ".svg", ".md", ".markdown", ".txt", ".docx", ".djvu", ".ps", ".eps",
})

LICENSE_SHORTHAND_URLS: dict[str, str] = {
    **{
        k: f"https://creativecommons.org/licenses/by/{v}/"
        for v in ("4.0", "3.0", "2.5", "2.0", "1.0")
        for k in (f"cc-by-{v}", f"cc by {v}")
    },
    **{
        k: f"https://creativecommons.org/licenses/by-{m}/{v}/"
        for m, vs in (("sa", ("4.0", "3.0")), ("nc", ("4.0",)), ("nc-sa", ("4.0",)), ("nc-nd", ("4.0",)), ("nd", ("4.0",)))
        for v in vs
        for k in (f"cc-by-{m}-{v}", f"cc by-{m} {v}")
    },
    **dict.fromkeys(("cc0-1.0", "cc0 1.0", "cc0"), "https://creativecommons.org/publicdomain/zero/1.0/"),
    **dict.fromkeys(("cc-pd", "cc-pddc", "publicdomain"), "https://creativecommons.org/licenses/publicdomain/"),
    "cc-pdm-1.0": "https://creativecommons.org/publicdomain/mark/1.0/",
    **dict.fromkeys(("apache-2.0", "apache 2.0"), "https://www.apache.org/licenses/LICENSE-2.0"),
    "mit": "https://opensource.org/licenses/MIT",
    "bsd-2-clause": "https://opensource.org/licenses/BSD-2-Clause",
    "bsd-3-clause": "https://opensource.org/licenses/BSD-3-Clause",
    "0bsd": "https://opensource.org/license/0bsd",
    **dict.fromkeys(("licenseref-publicdomain", "public-domain", "public domain", "pd"), "licenseref-publicdomain"),
    **dict.fromkeys(("licenseref-allrightsreserved", "all-rights-reserved", "all rights reserved", "arr"), "licenseref-allrightsreserved"),
    "licenseref-unverified": "licenseref-unverified",
    **dict.fromkeys(
        ("arxiv-1.0", "licenseref-arxiv-nonexclusive-distrib-1.0", "arxiv-nonexclusive-distrib-1.0", "nonexclusive-distrib-1.0"),
        "https://arxiv.org/licenses/nonexclusive-distrib/1.0/",
    ),
    **dict.fromkeys(
        ("licenseref-arxiv-assumed-1991-2003", "arxiv-assumed-1991-2003", "assumed-1991-2003"),
        "https://arxiv.org/licenses/assumed-1991-2003/",
    ),
}

# Normalized (`host/path`, lowercase) licenses permitted for Formal Papers intake.
# Non-Commercial (`CC BY-NC*`) and `All Rights Reserved` are unconditionally excluded.
REDISTRIBUTABLE_SOURCE_LICENSES: frozenset[str] = frozenset({
    "creativecommons.org/publicdomain/zero/1.0",
    "creativecommons.org/licenses/publicdomain",
    "creativecommons.org/publicdomain/mark/1.0",
    *(f"creativecommons.org/licenses/by/{v}" for v in ("4.0", "3.0", "2.5", "2.0", "1.0")),
    "apache.org/licenses/license-2.0",
    "opensource.org/licenses/mit",
    "opensource.org/licenses/bsd-2-clause",
    "opensource.org/licenses/bsd-3-clause",
    "opensource.org/license/0bsd",
    "licenseref-publicdomain",
})
DEFAULT_ALLOWED_ARXIV_LICENSES: frozenset[str] = REDISTRIBUTABLE_SOURCE_LICENSES | {
    "arxiv.org/licenses/nonexclusive-distrib/1.0",
    "arxiv.org/licenses/assumed-1991-2003",
    *(f"creativecommons.org/licenses/by-sa/{v}" for v in ("4.0", "3.0", "2.5", "2.0")),
    *(f"creativecommons.org/licenses/by-nd/{v}" for v in ("4.0", "3.0", "2.5", "2.0")),
}

LICENSE_ATTRIBUTION_SPECS: dict[str, dict[str, object]] = {
    key: {
        "spdx": spdx, "label": label, "full_name": full_name,
        "canonical_url": url, "legalcode_url": f"{url}legalcode" if legalcode else url,
        "requires_attribution": req_attr, "requires_share_alike": req_sa,
        "allows_apache_derivatives": apache_ok,
    }
    for key, spdx, label, full_name, url, legalcode, req_attr, req_sa, apache_ok in (
        ("creativecommons.org/licenses/by/4.0", "CC-BY-4.0", "CC BY 4.0", "Creative Commons Attribution 4.0 International (CC BY 4.0)", "https://creativecommons.org/licenses/by/4.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/3.0", "CC-BY-3.0", "CC BY 3.0", "Creative Commons Attribution 3.0 Unported (CC BY 3.0)", "https://creativecommons.org/licenses/by/3.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/2.5", "CC-BY-2.5", "CC BY 2.5", "Creative Commons Attribution 2.5 Generic (CC BY 2.5)", "https://creativecommons.org/licenses/by/2.5/", True, True, False, True),
        ("creativecommons.org/licenses/by/2.0", "CC-BY-2.0", "CC BY 2.0", "Creative Commons Attribution 2.0 Generic (CC BY 2.0)", "https://creativecommons.org/licenses/by/2.0/", True, True, False, True),
        ("creativecommons.org/licenses/by/1.0", "CC-BY-1.0", "CC BY 1.0", "Creative Commons Attribution 1.0 Generic (CC BY 1.0)", "https://creativecommons.org/licenses/by/1.0/", True, True, False, True),
        ("creativecommons.org/licenses/by-sa/4.0", "CC-BY-SA-4.0", "CC BY-SA 4.0", "Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0)", "https://creativecommons.org/licenses/by-sa/4.0/", True, True, True, False),
        ("creativecommons.org/licenses/by-sa/3.0", "CC-BY-SA-3.0", "CC BY-SA 3.0", "Creative Commons Attribution-ShareAlike 3.0 Unported (CC BY-SA 3.0)", "https://creativecommons.org/licenses/by-sa/3.0/", True, True, True, False),
        ("creativecommons.org/licenses/by-nd/4.0", "CC-BY-ND-4.0", "CC BY-ND 4.0", "Creative Commons Attribution-NoDerivatives 4.0 International (CC BY-ND 4.0)", "https://creativecommons.org/licenses/by-nd/4.0/", True, True, False, False),
        ("creativecommons.org/licenses/by-nd/3.0", "CC-BY-ND-3.0", "CC BY-ND 3.0", "Creative Commons Attribution-NoDerivatives 3.0 Unported (CC BY-ND 3.0)", "https://creativecommons.org/licenses/by-nd/3.0/", True, True, False, False),
        ("creativecommons.org/publicdomain/zero/1.0", "CC0-1.0", "CC0 1.0", "CC0 1.0 Universal (CC0 1.0) Public Domain Dedication", "https://creativecommons.org/publicdomain/zero/1.0/", True, False, False, True),
        ("creativecommons.org/licenses/publicdomain", "CC-PDDC", "CC Public Domain", "Creative Commons Public Domain Dedication and Certification", "https://creativecommons.org/licenses/publicdomain/", False, False, False, True),
        ("creativecommons.org/publicdomain/mark/1.0", "CC-PDM-1.0", "CC PDM 1.0", "Creative Commons Public Domain Mark 1.0", "https://creativecommons.org/publicdomain/mark/1.0/", False, False, False, True),
        ("arxiv.org/licenses/nonexclusive-distrib/1.0", "LicenseRef-arXiv-nonexclusive-distrib-1.0", "arXiv-1.0", "arXiv.org perpetual, non-exclusive license 1.0", "https://arxiv.org/licenses/nonexclusive-distrib/1.0/", False, False, False, False),
        ("arxiv.org/licenses/assumed-1991-2003", "LicenseRef-arXiv-assumed-1991-2003", "arXiv-assumed-1991-2003", "arXiv.org assumed 1991-2003 distribution license", "https://arxiv.org/licenses/assumed-1991-2003/", False, False, False, False),
        ("apache.org/licenses/license-2.0", "Apache-2.0", "Apache-2.0", "Apache License, Version 2.0 (Apache-2.0)", "https://www.apache.org/licenses/LICENSE-2.0", False, False, False, True),
        ("opensource.org/licenses/mit", "MIT", "MIT", "MIT License (MIT)", "https://opensource.org/licenses/MIT", False, False, False, True),
        ("licenseref-publicdomain", "LicenseRef-PublicDomain", "Public Domain", "Public Domain (LicenseRef-PublicDomain)", "", False, False, False, True),
        ("licenseref-allrightsreserved", "LicenseRef-AllRightsReserved", "All Rights Reserved", "All Rights Reserved (LicenseRef-AllRightsReserved)", "", False, False, False, False),
    )
}


class DisallowedLicenseError(ValueError):
  """Raised when a source carries a disallowed or unrecognized license."""


@dataclasses.dataclass(frozen=True)
class ArxivMetadata:
  """Source metadata and license record (from arXiv OAI-PMH or `formalization.yaml`)."""

  arxiv_id: str
  title: str
  authors: str
  categories: tuple[str, ...]
  license_url: str
  submitted_date: str
  updated_date: str
  latest_version: str = ""
  staged_version: str = ""
  doi: str = ""
  journal_ref: str = ""
  authors_list: tuple[str, ...] = ()
  license_spdx: str = ""
  source_category: str = ""
  source_id: str = ""
  source_url: str = ""
  year: int | None = None

  def resolved_authors_list(self) -> list[str]:
    if self.authors_list:
      return [a for a in self.authors_list if a.strip()]
    return formalization_yaml.split_authors_to_list(self.authors)

  @classmethod
  def from_formalization_yaml(
      cls, data: Mapping[str, object], fallback_arxiv_id: str = ""
  ) -> ArxivMetadata | None:
    sources = data.get("sources")
    if not isinstance(sources, list) or not sources or not isinstance(src := sources[0], Mapping):
      return None
    _s = lambda k: str(src.get(k) or "").strip()
    raw_aus = src.get("authors")
    au_list = tuple(a.strip() for a in raw_aus if isinstance(a, str) and a.strip()) if isinstance(raw_aus, list) else ()
    lic_spdx, sid = _s("license"), _s("id")
    cls_obj = data.get("classification")
    raw_cats = cls_obj.get("arxiv") if isinstance(cls_obj, Mapping) else None
    cats = tuple(str(x).strip() for x in raw_cats if str(x).strip()) if isinstance(raw_cats, list) else ()
    arxiv_id = _s("arxiv") or (
        strip_arxiv_version(sid[6:]) if sid.lower().startswith("arxiv:")
        else (fallback_arxiv_id if src.get("source_category") == "arxiv" else "")
    )
    yr = src.get("year")
    return cls(
        arxiv_id=arxiv_id, title=_s("title"), authors=", ".join(au_list), categories=cats,
        license_url=_s("license_url") or resolve_canonical_license_url(lic_spdx),
        submitted_date=_s("submitted_date"), updated_date=_s("updated_date"),
        staged_version=_s("arxiv_version"), doi=_s("doi"), journal_ref=_s("venue"),
        authors_list=au_list, license_spdx=lic_spdx, source_category=_s("source_category"),
        source_id=sid, source_url=_s("url"),
        year=yr if isinstance(yr, int) and not isinstance(yr, bool) else None,
    )


def normalize_license_url(raw_url: str) -> str:
  """Normalizes a license URL or SPDX shorthand to lowercase `host/path`."""
  if not (cleaned := raw_url.strip()):
    return ""
  cleaned = LICENSE_SHORTHAND_URLS.get(" ".join(cleaned.split()).lower(), cleaned)
  parsed = urllib.parse.urlparse(cleaned)
  if parsed.scheme and parsed.netloc:
    host = parsed.netloc.lower().removeprefix("www.")
    path = re.sub(r"/{2,}", "/", parsed.path.strip("/")).lower()
    return f"{host}/{path}" if path else host
  return re.sub(r"^https?://(?:www\.)?", "", cleaned, flags=re.IGNORECASE).strip("/").lower()


def resolve_canonical_license_url(raw_license: str) -> str:
  """Resolves a raw license URL or SPDX shorthand (e.g. `cc-by-4.0`) to a canonical URL."""
  if not (cleaned := raw_license.strip()):
    return ""
  if shorthand := LICENSE_SHORTHAND_URLS.get(" ".join(cleaned.split()).lower()):
    return shorthand
  spec = LICENSE_ATTRIBUTION_SPECS.get(normalize_license_url(cleaned))
  if spec and spec.get("canonical_url") and not cleaned.startswith(("http://", "https://")):
    return str(spec["canonical_url"])
  return cleaned


def classify_license_redistribution(license_url: str) -> str:
  """Returns `'redistributable'` or `'link_only'` for an allowed license URL."""
  return "redistributable" if normalize_license_url(license_url) in REDISTRIBUTABLE_SOURCE_LICENSES else "link_only"


def describe_license_attribution(license_url: str) -> dict[str, object] | None:
  """Returns structured attribution and derivative-work rules for `license_url`."""
  if not (norm := normalize_license_url(license_url)):
    return None
  if (spec := LICENSE_ATTRIBUTION_SPECS.get(norm)) is not None:
    return dict(spec)
  raw = license_url.strip()
  return {
      "spdx": None, "label": norm, "full_name": raw, "canonical_url": raw, "legalcode_url": raw,
      "requires_attribution": bool(re.search(r"creativecommons\.org/licenses/by(?:-|/|$)", norm)),
      "requires_share_alike": bool(re.search(r"creativecommons\.org/licenses/by-sa(?:-|/|$)", norm)),
      "allows_apache_derivatives": False,
  }


def extract_supplied_copyright(tex_paths: Sequence[Path]) -> str | None:
  """Extracts an explicit author/publisher copyright notice from compiled `.tex`."""
  for path in tex_paths:
    if not path.is_file() or path.suffix.lower() != ".tex":
      continue
    in_bib = False
    for raw_ln in path.read_text(encoding="utf-8", errors="replace").splitlines():
      s = raw_ln.strip()
      if not s or s.startswith("%"):
        continue
      if r"\end{document}" in s:
        break
      if r"\begin{thebibliography}" in s:
        in_bib = True
      elif r"\end{thebibliography}" in s:
        in_bib = False
      if not in_bib and not s.startswith((r"\newblock", r"\bibitem")):
        if m := SUPPLIED_COPYRIGHT_LINE_RE.search(strip_tex_line_comment(s)):
          return " ".join(m.group(0).split())
  return None


def validate_arxiv_license(
    license_url: str,
    arxiv_id: str,
    *,
    year: int | None = None,
    source_category: str = "",
    has_arxiv: bool | None = None,
) -> str:
  """Validates `license_url` against the Formal Papers license allowlist."""
  norm = normalize_license_url(license_url)
  if not norm:
    raise DisallowedLicenseError(f"Refusing arXiv:{arxiv_id}: missing license metadata.")
  if NON_COMMERCIAL_LICENSE_RE.search(norm):
    raise DisallowedLicenseError(
        f"Refusing arXiv:{arxiv_id}: Non-Commercial license {license_url!r} is excluded by Formal Papers policy."
    )
  if norm == "licenseref-publicdomain":
    ident = strip_arxiv_version(arxiv_id or "")
    is_arxiv = (
        source_category.strip().lower() == "arxiv"
        or (bool(has_arxiv) if has_arxiv is not None else (
            ident.lower().startswith(("arxiv-", "arxiv:")) or bool(_ARXIV_BASE_RE.match(ident))
        ))
    )
    if is_arxiv:
      raise DisallowedLicenseError(
          f"Refusing {arxiv_id}: `LicenseRef-PublicDomain` is invalid for arXiv sources "
          "(use `CC0-1.0` for arXiv publicdomain/zero/1.0 works)."
      )
    max_pd = formalization_yaml.PRE_1931_PUBLIC_DOMAIN_MAX_YEAR
    if isinstance(year, bool) or not isinstance(year, int) or year > max_pd:
      raise DisallowedLicenseError(
          f"Refusing {arxiv_id}: `LicenseRef-PublicDomain` requires an explicit pre-1931 integer `year <= {max_pd}`, got {year!r}."
      )
  if norm not in DEFAULT_ALLOWED_ARXIV_LICENSES:
    raise DisallowedLicenseError(
        f"Refusing arXiv:{arxiv_id}: license {license_url!r} is not in the allowed Formal Papers license set."
    )
  return license_url.strip()


def extract_arxiv_version(fetch_id: str) -> str:
  m = re.search(r"(v\d+)$", fetch_id.strip(), re.IGNORECASE)
  return m.group(1).lower() if m else ""


def strip_arxiv_version(fetch_id: str) -> str:
  return re.sub(r"v\d+$", "", fetch_id.strip(), flags=re.IGNORECASE)


def _infer_copyright_year(submitted_date: str, updated_date: str, arxiv_id: str) -> str:
  for d in (submitted_date, updated_date):
    if m := re.match(r"^(\d{4})\b", d.strip()):
      return m.group(1)
  base = strip_arxiv_version(arxiv_id)
  m = re.match(r"^(?:[a-z-]+(?:\.[a-z]{2})?/)?(\d{2})(\d{2})(?:\.\d{4,5}|\d{3})$", base, re.I)
  if m and 1 <= int(m.group(2)) <= 12:
    yy = int(m.group(1))
    return f"{1900 + yy if yy >= 91 else 2000 + yy:04d}"
  return ""


def _parse_rfc2822_to_iso_date(raw_date: str) -> str:
  cleaned = raw_date.strip()
  if not cleaned or re.match(r"^\d{4}-\d{2}-\d{2}$", cleaned):
    return cleaned
  try:
    return email.utils.parsedate_to_datetime(cleaned).date().isoformat()
  except (ValueError, TypeError):
    return ""


def _http_get_bytes(
    url: str, allowed_hosts: Collection[str], max_bytes: int,
    timeout: float = 30.0, max_attempts: int = 3,
) -> bytes:
  """Fetches `url` over HTTPS with host validation and retry/backoff."""
  parsed = urllib.parse.urlparse(url)
  if parsed.scheme != "https" or parsed.hostname not in allowed_hosts:
    raise ValueError(f"Disallowed HTTPS URL: {url}")
  last_err: Exception | None = None
  for attempt in range(max_attempts):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT}, method="GET")
    try:
      with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = resp.read(max_bytes + 1)
      if len(data) > max_bytes:
        raise ValueError(f"Response from {url} exceeded {max_bytes} bytes.")
      return data
    except urllib.error.HTTPError as exc:
      if exc.code not in RETRYABLE_HTTP_CODES or attempt + 1 >= max_attempts:
        raise
      last_err = exc
      ra = (exc.headers.get("Retry-After") or "").strip() if exc.headers else ""
      time.sleep(float(ra) if ra.isdigit() else 1.5 * (2**attempt))
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
      last_err = exc
      if attempt + 1 >= max_attempts:
        break
      time.sleep(1.5 * (2**attempt))
  raise RuntimeError(f"HTTP GET failed for {url}: {last_err}")


def fetch_abs_license_fallback(base_id: str) -> str:
  """Scrapes `<div class="abs-license">` on `arxiv.org/abs/<id>` as a license fallback."""
  enc = "/".join(urllib.parse.quote(p, safe="") for p in base_id.split("/"))
  try:
    html = _http_get_bytes(
        f"https://arxiv.org/abs/{enc}", ("arxiv.org", "export.arxiv.org"), 2 * 1024 * 1024, 20.0
    ).decode("utf-8", errors="replace")
  except (urllib.error.URLError, TimeoutError, OSError, RuntimeError, ValueError):
    return ""
  m = ABS_LICENSE_HREF_RE.search(html)
  return m.group(1).strip() if m else ""


def parse_arxiv_raw_record(record_elem: ET.Element) -> ArxivMetadata | None:
  """Parses `<oai:record>` in `arXivRaw` format; returns `None` if deleted."""
  header = record_elem.find("oai:header", OAI_NS)
  if header is not None and header.attrib.get("status") == "deleted":
    return None
  if (raw := record_elem.find(".//arXivRaw:arXivRaw", OAI_NS)) is None:
    return None

  _field = lambda tag: " ".join((raw.findtext(f"arXivRaw:{tag}", default="", namespaces=OAI_NS) or "").split())
  title, authors, license_url = _field("title"), _field("authors"), _field("license")
  submitted = updated = latest_ver = ""
  if versions := raw.findall("arXivRaw:version", OAI_NS):
    v1 = next((v for v in versions if v.attrib.get("version") == "v1"), versions[0])
    submitted = _parse_rfc2822_to_iso_date(v1.findtext("arXivRaw:date", default="", namespaces=OAI_NS) or "")
    updated = _parse_rfc2822_to_iso_date(versions[-1].findtext("arXivRaw:date", default="", namespaces=OAI_NS) or "")
    latest_ver = versions[-1].attrib.get("version", f"v{len(versions)}")
  if not license_url and submitted and submitted < ASSUMED_PRE_2004_CUTOFF:
    license_url = ASSUMED_PRE_2004_LICENSE_URL

  parsed_au = tuple(formalization_yaml.split_authors_to_list(authors))
  return ArxivMetadata(
      arxiv_id=_field("id"),
      title=formalization_yaml.decode_tex_accents(title, strip_protective_braces=False) or title,
      authors=", ".join(parsed_au) if parsed_au else authors,
      categories=tuple(_field("categories").split()),
      license_url=license_url,
      submitted_date=submitted,
      updated_date=updated or submitted,
      latest_version=latest_ver,
      doi=_field("doi"),
      journal_ref=_field("journal-ref"),
      authors_list=parsed_au,
  )


def fetch_arxiv_metadata(fetch_id: str) -> ArxivMetadata:
  """Fetches `ArxivMetadata` for `fetch_id` from arXiv OAI-PMH (`arXivRaw`)."""
  base_id = strip_arxiv_version(fetch_id)
  query = urllib.parse.urlencode({
      "verb": "GetRecord", "identifier": f"oai:arXiv.org:{base_id}", "metadataPrefix": "arXivRaw",
  })
  last_err: Exception | None = None
  for endpoint in OAI_PMH_ENDPOINTS:
    try:
      root = ET.fromstring(_http_get_bytes(
          f"{endpoint}?{query}", ("oaipmh.arxiv.org", "export.arxiv.org"), MAX_METADATA_BYTES
      ))
    except (ET.ParseError, RuntimeError, urllib.error.URLError, ValueError) as exc:
      last_err = exc
      continue
    if (err := root.find("oai:error", OAI_NS)) is not None:
      raise ValueError(
          f"arXiv OAI-PMH error for {base_id!r} ({err.attrib.get('code', 'unknown')}): {(err.text or '').strip()}"
      )
    rec = root.find(".//oai:record", OAI_NS)
    if (meta := parse_arxiv_raw_record(rec) if rec is not None else None) is None:
      raise ValueError(f"arXiv record {base_id!r} is missing or deleted.")
    if not meta.license_url and (fb := fetch_abs_license_fallback(base_id)):
      meta = dataclasses.replace(meta, license_url=fb)
    return meta
  raise RuntimeError(f"Failed to query arXiv metadata for {base_id}: {last_err}")


def download_arxiv_eprint(fetch_id: str) -> bytes:
  """Downloads e-print source bundle from HTTPS arXiv endpoints."""
  enc = "/".join(urllib.parse.quote(p, safe="") for p in fetch_id.split("/"))
  last_err: Exception | None = None
  for host in ("export.arxiv.org", "arxiv.org"):
    try:
      return _http_get_bytes(
          f"https://{host}/e-print/{enc}", ("arxiv.org", "export.arxiv.org"), MAX_DOWNLOAD_BYTES, 45.0
      )
    except (urllib.error.URLError, TimeoutError, OSError, RuntimeError) as exc:
      last_err = exc
  raise RuntimeError(f"Failed to download arXiv source for {fetch_id}: {last_err}")


def sanitize_slug(raw: str) -> str:
  s = re.sub(r"[^A-Za-z0-9._-]+", "-", raw.strip().replace("/", "-").replace("\\", "-"))
  return re.sub(r"-{2,}", "-", s).strip("-.") or "paper"


def parse_arxiv_spec(spec: str) -> tuple[str, str]:
  """Extracts `(fetch_id, slug)` from an arXiv ID or URL."""
  raw = re.sub(r"^https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|e-print)/", "", spec.strip())
  raw = re.sub(r"\.pdf$", "", re.sub(r"^arXiv:", "", raw, flags=re.I), flags=re.I)
  raw = raw.split("?", 1)[0].split("#", 1)[0].strip("/")
  base = re.sub(r"v\d+$", "", raw)
  if raw and (re.match(r"^\d{4}\.\d{4,5}$", base) or re.match(r"^[a-z-]+(?:\.[A-Z]{2})?/\d{7}$", base)):
    return raw, sanitize_slug(f"arxiv-{base}")
  raise ValueError(f"Unrecognized arXiv identifier/URL: {spec!r}")


def verify_within_directory(base_dir: Path, target_path: Path) -> Path:
  base, target = base_dir.resolve(), target_path.resolve()
  if target != base and not target.is_relative_to(base):
    raise ValueError(f"Refusing path outside target directory: {target_path}")
  return target


def normalize_archive_member_path(member_name: str) -> str:
  cleaned = re.sub(r"^(?:\./)+", "", member_name.replace("\\", "/").strip())
  norm = posixpath.normpath(cleaned)
  if not norm or norm in (".", "..") or norm.startswith(("/", "../")):
    raise ValueError(f"Unsafe archive member path: {member_name!r}")
  return norm


def safe_write_bytes(base_dir: Path, rel_path: str, payload: bytes) -> Path:
  if len(payload) > MAX_MEMBER_BYTES:
    raise ValueError(f"File {rel_path!r} exceeds {MAX_MEMBER_BYTES} byte safety cap.")
  dest = verify_within_directory(base_dir, base_dir / normalize_archive_member_path(rel_path))
  if dest == base_dir.resolve():
    raise ValueError(f"Invalid destination path: {rel_path!r}")
  dest.parent.mkdir(parents=True, exist_ok=True)
  dest.write_bytes(payload)
  return dest


def extract_tar_stream(tar_obj: tarfile.TarFile, dest_dir: Path) -> list[str]:
  written: list[str] = []
  for member in tar_obj.getmembers():
    if not member.isfile() or member.size > MAX_MEMBER_BYTES:
      continue
    norm_rel = normalize_archive_member_path(member.name)
    if posixpath.basename(norm_rel).lower() in BLOCKED_ARCHIVE_METADATA_LOWER:
      continue
    if (extracted := tar_obj.extractfile(member)) is not None:
      with extracted:
        safe_write_bytes(dest_dir, norm_rel, extracted.read(MAX_MEMBER_BYTES + 1))
      written.append(norm_rel)
  return sorted(written)


def extract_gzip_original_filename(raw_bytes: bytes) -> str:
  """Extracts a sanitized basename from a gzip RFC 1952 `FNAME` header, or `""`."""
  if len(raw_bytes) < 10 or raw_bytes[:2] != b"\x1f\x8b" or raw_bytes[2] != 8:
    return ""
  flg = raw_bytes[3]
  if not (flg & 0x08):
    return ""
  pos = 10
  if flg & 0x04:
    if pos + 2 > len(raw_bytes):
      return ""
    xlen = int.from_bytes(raw_bytes[pos : pos + 2], "little")
    pos += 2 + xlen
  end = raw_bytes.find(b"\x00", pos)
  if end < 0:
    return ""
  raw_name = raw_bytes[pos:end]
  try:
    decoded = raw_name.decode("utf-8")
  except UnicodeDecodeError:
    decoded = raw_name.decode("latin-1")
  base = posixpath.basename(decoded.replace("\\", "/").strip())
  base = re.sub(r"\.gz$", "", base, flags=re.I)
  if (
      not base
      or base in (".", "..")
      or base.startswith(".")
      or any(ord(ch) < 32 or ord(ch) == 127 or ch in '<>:"|?*' for ch in base)
      or base.lower() in BLOCKED_ARCHIVE_METADATA_LOWER
  ):
    return ""
  return base


def _single_file_gzip_target(raw_bytes: bytes, default_stem: str, *, is_pdf: bool) -> str:
  """Resolves the output filename for a single-file gzip payload, preserving `FNAME`."""
  fname = extract_gzip_original_filename(raw_bytes)
  if not fname:
    return f"{default_stem}.{'pdf' if is_pdf else 'tex'}"
  root, ext = posixpath.splitext(fname)
  ext_low = ext.lower()
  if is_pdf:
    if ext_low == ".pdf":
      return fname
    return f"{fname}.pdf" if (not ext or ext[1:].isdigit()) else f"{root}.pdf"
  if ext_low in (".tex", ".ltx", ".latex"):
    return fname
  if not ext or ext[1:].isdigit():
    return f"{fname}.tex"
  return f"{root}.tex"


def unpack_bytes_bundle(
    raw_bytes: bytes, dest_dir: Path, intake_dir: Path, default_stem: str = "main"
) -> tuple[list[str], list[str]]:
  """Unpacks archive/source bytes into `dest_dir` or `intake_dir`."""
  if raw_bytes.startswith(b"%PDF-"):
    return [], [str(safe_write_bytes(intake_dir, f"{default_stem}.pdf", raw_bytes))]

  if raw_bytes[:2] == b"\x1f\x8b":
    try:
      with tarfile.open(mode="r:gz", fileobj=io.BytesIO(raw_bytes)) as tf:
        if files := extract_tar_stream(tf, dest_dir):
          return files, []
    except tarfile.TarError:
      pass
    decompressed = gzip.decompress(raw_bytes)
    if decompressed.startswith(b"%PDF-"):
      target = _single_file_gzip_target(raw_bytes, default_stem, is_pdf=True)
      return [], [str(safe_write_bytes(intake_dir, target, decompressed))]
    target = _single_file_gzip_target(raw_bytes, default_stem, is_pdf=False)
    safe_write_bytes(dest_dir, target, decompressed)
    return [target], []

  if raw_bytes[:4] == b"PK\x03\x04":
    written: list[str] = []
    with zipfile.ZipFile(io.BytesIO(raw_bytes)) as zf:
      for info in zf.infolist():
        if info.is_dir() or info.file_size > MAX_MEMBER_BYTES:
          continue
        norm_rel = normalize_archive_member_path(info.filename)
        if posixpath.basename(norm_rel).lower() not in BLOCKED_ARCHIVE_METADATA_LOWER:
          safe_write_bytes(dest_dir, norm_rel, zf.read(info.filename))
          written.append(norm_rel)
    return sorted(written), []

  try:
    with tarfile.open(mode="r:", fileobj=io.BytesIO(raw_bytes)) as tf:
      if files := extract_tar_stream(tf, dest_dir):
        return files, []
  except tarfile.TarError:
    pass

  safe_write_bytes(dest_dir, f"{default_stem}.tex", raw_bytes)
  return [f"{default_stem}.tex"], []


def wrap_latex_document(body: str, title: str = "Mathematical Notes") -> str:
  return (
      "\\documentclass[11pt]{article}\n"
      "\\usepackage{amsmath,amssymb,amsthm,mathtools}\n"
      "\\newtheorem{theorem}{Theorem}[section]\n"
      "\\newtheorem{lemma}[theorem]{Lemma}\n"
      "\\newtheorem{proposition}[theorem]{Proposition}\n"
      "\\newtheorem{corollary}[theorem]{Corollary}\n"
      "\\theoremstyle{definition}\n"
      "\\newtheorem{definition}[theorem]{Definition}\n"
      "\\newtheorem{example}[theorem]{Example}\n"
      "\\theoremstyle{remark}\n"
      "\\newtheorem{remark}[theorem]{Remark}\n\n"
      f"\\title{{{title}}}\n\\date{{}}\n\n"
      f"\\begin{{document}}\n\\maketitle\n\n{body.strip()}\n\n\\end{{document}}\n"
  )


def _is_full_tex(txt: str) -> bool:
  return "\\documentclass" in txt or "\\begin{document}" in txt


def extract_braced(txt: str, cmd_regex: str) -> list[str]:
  results: list[str] = []
  for m in re.finditer(cmd_regex + r"\s*\{", txt):
    pos, depth = m.end(), 1
    while pos < len(txt) and depth > 0:
      ch = txt[pos]
      if ch == "\\":
        pos += 2
        continue
      depth += (ch == "{") - (ch == "}")
      pos += 1
    if depth == 0:
      results.append(txt[m.end() : pos - 1])
  return results


def strip_tex_line_comment(line: str) -> str:
  i, n = 0, len(line)
  while i < n:
    if line[i] == "\\":
      i += 2
    elif line[i] == "%":
      return line[:i]
    else:
      i += 1
  return line


def find_post_end_document_tail(tex_text: str) -> tuple[int, int] | None:
  """Returns `(end_doc_line, trailing_noncomment_lines)` if text trails `\\end{document}`."""
  in_skip: str | None = None
  end_line: int | None = None
  trailing = 0
  for lineno, raw_line in enumerate(tex_text.splitlines(), start=1):
    if in_skip is not None:
      if re.search(rf"\\end\s*\{{\s*{re.escape(in_skip)}\s*\}}", raw_line):
        in_skip = None
      continue
    active = strip_tex_line_comment(raw_line)
    for env in _VERBATIM_LIKE_ENVS:
      if m_beg := re.search(rf"\\begin\s*\{{\s*{re.escape(env)}\s*\}}", active):
        if not re.search(rf"\\end\s*\{{\s*{re.escape(env)}\s*\}}", active[m_beg.end() :]):
          in_skip = env
        active = active[: m_beg.start()]
        break
    if end_line is None:
      if m_end := _END_DOCUMENT_RE.search(active):
        end_line = lineno
        trailing += bool(re.sub(r"\\endinput\b", "", active[m_end.end() :]).strip())
    elif _BEGIN_DOCUMENT_RE.search(active):
      return None
    elif re.sub(r"\\endinput\b", "", active).strip():
      trailing += 1
  return (end_line, trailing) if (end_line is not None and trailing > 0) else None


def _rel_or_posix(path: Path, base: Path) -> str:
  rp, rb = path.resolve(), base.resolve()
  return rp.relative_to(rb).as_posix() if rp.is_relative_to(rb) else str(rp)


def detect_post_end_document_content(source_dir: Path, repo_root: Path) -> list[dict[str, object]]:
  if not source_dir.is_dir():
    return []
  return [
      {"file": _rel_or_posix(p, repo_root), "end_document_line": tail[0], "trailing_noncomment_lines": tail[1]}
      for p in sorted(source_dir.rglob("*.tex"))
      if (tail := find_post_end_document_tail(p.read_text(encoding="utf-8", errors="replace"))) is not None
  ]


def detect_main_tex_and_metadata(source_dir: Path, repo_root: Path) -> tuple[list[str], str, str, str]:
  """Returns `(rel_tex_files, main_tex_rel, title, authors)` from staged `.tex` files."""
  tex_paths = sorted(source_dir.rglob("*.tex")) if source_dir.is_dir() else []
  if not tex_paths:
    return [], "", "", ""

  cands: list[tuple[int, Path, str]] = []
  for p in tex_paths:
    txt = p.read_text(encoding="utf-8", errors="replace")
    tail = find_post_end_document_tail(txt)
    comp = "\n".join(txt.splitlines()[: tail[0]]) if tail else txt
    score = (
        100 * ("\\begin{document}" in comp)
        + 10 * (p.stem.lower() in ("main", "paper", "ms", "article"))
        - len(p.relative_to(source_dir).parts)
    )
    cands.append((score, p, comp))
  cands.sort(key=lambda it: (-it[0], str(it[1])))

  title = ""
  authors: list[str] = []
  for _, _, txt in cands:
    if not title and (t_args := extract_braced(txt, r"\\title(?:\[[^\]]*\])?")):
      title = " ".join(re.sub(r"\\thanks\{[^{}]*\}", "", t_args[0]).split())
    if not authors:
      for a in extract_braced(txt, r"\\author(?:\[[^\]]*\])?"):
        cleaned = " ".join(re.sub(r"\\[a-zA-Z]+\{[^{}]*\}", "", re.sub(r"\\thanks\{[^{}]*\}", "", a)).split())
        if cleaned:
          authors.append(cleaned)
  return [_rel_or_posix(p, repo_root) for p in tex_paths], _rel_or_posix(cands[0][1], repo_root), title, ", ".join(authors)


def stage_local_input(
    input_path: Path, dest_dir: Path, intake_dir: Path, wrap_tex: bool, title: str
) -> list[str]:
  """Stages a single `--input` path into `dest_dir` or `intake_dir`."""
  if not input_path.exists():
    raise FileNotFoundError(f"Input path does not exist: {input_path}")

  if input_path.is_dir():
    intake: list[str] = []
    for child in sorted(input_path.rglob("*")):
      if not child.is_file():
        continue
      rel_p = child.relative_to(input_path)
      if child.name.lower() in BLOCKED_ARCHIVE_METADATA_LOWER or any(pt.startswith(".") for pt in rel_p.parts):
        continue
      ext, data = child.suffix.lower(), child.read_bytes()
      if ext in TEX_SOURCE_EXTS or (ext not in BINARY_OR_NOTE_EXTS and len(data) <= MAX_MEMBER_BYTES):
        safe_write_bytes(dest_dir, rel_p.as_posix(), data)
      else:
        intake.append(str(safe_write_bytes(intake_dir, rel_p.as_posix(), data)))
    return intake

  low = input_path.name.lower()
  if low.endswith((".tar.gz", ".tgz", ".tar", ".zip")) or (low.endswith(".gz") and not low.endswith(".synctex.gz")):
    stem = re.sub(r"\.(?:tar\.gz|tgz|tar|zip|(?:tex|ltx|latex|pdf)\.gz|gz)$", "", input_path.name, flags=re.I) or "main"
    return unpack_bytes_bundle(input_path.read_bytes(), dest_dir, intake_dir, sanitize_slug(stem))[1]

  ext, data, name = input_path.suffix.lower(), input_path.read_bytes(), input_path.name
  if ext in TEX_SOURCE_EXTS:
    if ext == ".tex" and wrap_tex and not _is_full_tex(txt := decode_tex_bytes(data)):
      data = wrap_latex_document(txt, title or input_path.stem).encode("utf-8")
    safe_write_bytes(dest_dir, name, data)
    return []
  if ext in (".md", ".markdown", ".txt"):
    txt = decode_tex_bytes(data)
    if _is_full_tex(txt) or wrap_tex:
      body = txt if _is_full_tex(txt) else wrap_latex_document(txt, title or input_path.stem)
      safe_write_bytes(dest_dir, f"{input_path.stem}.tex", body.encode("utf-8"))
      return []
  return [str(safe_write_bytes(intake_dir, name, data))]


def _has_staged_files(src_d: Path, int_d: Path) -> bool:
  return (
      src_d.is_dir()
      and any(
          p.is_file()
          and p.name.lower() not in BLOCKED_ARCHIVE_METADATA_LOWER
          and not any(pt.startswith(".") for pt in p.relative_to(src_d).parts)
          for p in src_d.rglob("*")
      )
  ) or (int_d.is_dir() and any(p.is_file() for p in int_d.rglob("*")))


def _is_standalone_work_root(repo_root: Path, slug: str = "") -> bool:
  root = repo_root.resolve()
  if (root / "PaperLib.lean").is_file():
    return False
  if slug and ((root / "source/Papers" / slug).is_dir() or (root / "Papers" / slug / FORMALIZATION_YAML_FILENAME).is_file()):
    return False
  if (root / ".source").is_dir():
    return True
  fyaml = root / FORMALIZATION_YAML_FILENAME
  if fyaml.is_file() and not (root / "source/Papers").is_dir():
    try:
      doc = formalization_yaml.load_formalization_yaml_file(fyaml)
    except (OSError, formalization_yaml.FormalizationYamlError):
      return True
    return bool(isinstance(doc.get("sources"), list) and doc["sources"])
  return False


def _infer_standalone_slug(work_root: Path) -> str:
  fyaml = work_root / FORMALIZATION_YAML_FILENAME
  if fyaml.is_file():
    try:
      doc = formalization_yaml.load_formalization_yaml_file(fyaml)
    except (OSError, formalization_yaml.FormalizationYamlError):
      doc = {}
    if isinstance(doc, Mapping):
      if (meta := ArxivMetadata.from_formalization_yaml(doc)) and meta.arxiv_id:
        try:
          return parse_arxiv_spec(meta.arxiv_id)[1]
        except ValueError:
          pass
      if isinstance(proj := doc.get("project"), Mapping) and (pname := str(proj.get("name") or "").strip()):
        return sanitize_slug(pname.removeprefix("Papers_"))
  if (papers_dir := work_root / "Papers").is_dir():
    if len(subs := [d.name for d in sorted(papers_dir.iterdir()) if d.is_dir()]) == 1:
      return sanitize_slug(subs[0])
  if work_root.parent.name == "arxiv":
    try:
      return parse_arxiv_spec(work_root.name)[1]
    except ValueError:
      pass
  return sanitize_slug(work_root.name)


def _paper_formalization_yaml_path(
    repo_root: Path, slug: str, *, standalone: bool = False, dest_dir: Path | None = None
) -> Path:
  if dest_dir is not None and dest_dir.name == ".source":
    return dest_dir.resolve().parent / FORMALIZATION_YAML_FILENAME
  if standalone:
    return repo_root.resolve() / FORMALIZATION_YAML_FILENAME
  papers_root = (repo_root.resolve() / "Papers").resolve()
  return verify_within_directory(papers_root, papers_root / slug) / FORMALIZATION_YAML_FILENAME


def _apply_env_source_license(meta: ArxivMetadata | None, fallback_arxiv_id: str = "") -> ArxivMetadata | None:
  """Applies authoritative `FORMAL_PAPERS_SOURCE_LICENSE` override/fallback to `meta`."""
  if not (env_lic := resolve_canonical_license_url(os.environ.get("FORMAL_PAPERS_SOURCE_LICENSE", ""))):
    return meta
  try:
    env_spdx = formalization_yaml.normalize_license_to_v04(env_lic)
  except formalization_yaml.FormalizationYamlError:
    env_spdx = ""
  if meta is not None:
    return dataclasses.replace(meta, license_url=env_lic, license_spdx=env_spdx or meta.license_spdx)
  return ArxivMetadata(
      arxiv_id=fallback_arxiv_id, title="", authors="", categories=(),
      license_url=env_lic, submitted_date="", updated_date="", license_spdx=env_spdx,
  )


def _load_cached_arxiv_metadata(
    dest_dir: Path, fallback_arxiv_id: str = "", *,
    repo_root: Path | None = None, slug: str = "", standalone: bool = False,
) -> ArxivMetadata | None:
  eff_slug = slug or (dest_dir.parent.name if dest_dir.name == ".source" else dest_dir.name)
  eff_root = repo_root or (
      dest_dir.parent if dest_dir.name == ".source"
      else (dest_dir.parents[2] if dest_dir.parent.name == "Papers" and dest_dir.parent.parent.name == "source" else None)
  )
  cands: list[Path] = []
  if dest_dir.name == ".source":
    cands.append(dest_dir.resolve().parent / FORMALIZATION_YAML_FILENAME)
  if eff_root is not None:
    if standalone:
      cands.append(eff_root.resolve() / FORMALIZATION_YAML_FILENAME)
    if eff_slug:
      cands.append(_paper_formalization_yaml_path(eff_root, eff_slug))
  cands.append(dest_dir / FORMALIZATION_YAML_FILENAME)

  seen: set[Path] = set()
  for cand in cands:
    if (rc := cand.resolve()) not in seen and cand.is_file():
      seen.add(rc)
      try:
        doc = formalization_yaml.load_formalization_yaml_file(cand)
      except (OSError, formalization_yaml.FormalizationYamlError):
        continue
      if (ym := ArxivMetadata.from_formalization_yaml(doc, fallback_arxiv_id)) is not None:
        return _apply_env_source_license(ym, fallback_arxiv_id)
  return _apply_env_source_license(None, fallback_arxiv_id)


def _wrap_lean_comment_lines(sentences: Sequence[str], width: int = 96) -> str:
  """Formats a `/- Source paper attribution (adapted work): ... -/` block <= 100 cols."""
  wrapped = textwrap.wrap(
      " ".join(s.strip() for s in sentences if s.strip()),
      width=width, initial_indent="   ", subsequent_indent="   ",
      break_long_words=False, break_on_hyphens=False,
  )
  return "\n".join(["/- Source paper attribution (adapted work):", *wrapped, "-/"])


def build_attribution_templates(
    *,
    slug: str,
    arxiv_id: str,
    staged_version: str,
    title: str,
    authors: str,
    license_attr: dict[str, object] | None,
    supplied_copyright: str | None,
    submitted_date: str = "",
    updated_date: str = "",
    doi: str = "",
    journal_ref: str = "",
    readme_rel: str = "",
) -> tuple[str | None, str | None]:
  """Builds ready-to-paste `(lean_attribution_header, readme_attribution_markdown)`."""
  if not license_attr:
    return None, None
  spdx = str(license_attr.get("spdx") or "")
  req_attr = bool(license_attr.get("requires_attribution"))
  is_pd = spdx in ("CC0-1.0", "CC-PDDC", "CC-PDM-1.0")
  if not req_attr and not is_pd:
    return None, None

  label = str(license_attr.get("label") or "")
  full_name = str(license_attr.get("full_name") or label)
  canonical_url = str(license_attr.get("canonical_url") or "")
  legalcode_url = str(license_attr.get("legalcode_url") or canonical_url)
  req_sa = bool(license_attr.get("requires_share_alike"))

  _clean = lambda s: " ".join(s.split()).replace("-/", "- /").strip()
  c_title = _clean(title or slug)
  c_authors = _clean(authors or "the author(s)")
  c_supplied = _clean(supplied_copyright) if supplied_copyright else ""
  ver = staged_version.strip()
  abs_url = f"https://arxiv.org/abs/{arxiv_id}" if arxiv_id else ""
  id_ver = f"arXiv:{arxiv_id}{ver}" if arxiv_id else slug
  id_paren = f"arXiv:{arxiv_id} ({ver})" if (arxiv_id and ver) else id_ver
  yr = f"{y} " if (y := _infer_copyright_year(submitted_date, updated_date, arxiv_id)) else ""

  if is_pd:
    copyright_md = f"Dedicated to the public domain under {full_name}{f' ({c_supplied})' if c_supplied else ''}."
    copyright_lean = f"Public domain dedication under {label} ({canonical_url})"
  else:
    copyright_lean = f"Original paper copyright (c) {yr}the author(s)"
    copyright_md = (
        (c_supplied if re.search(r"copyright|©|\(c\)", c_supplied, re.I) else f"Copyright © {c_supplied}")
        if c_supplied else f"Copyright © {yr}{c_authors} (retained under {label})."
    )

  sec_ref = (
      f"Section 5 of {label}; " if spdx in ("CC-BY-4.0", "CC-BY-SA-4.0")
      else f"Sections 5–6 of {label}; " if spdx in ("CC-BY-3.0", "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0", "CC-BY-SA-3.0")
      else "Section 4(b) of CC0 1.0; " if spdx == "CC0-1.0"
      else ""
  )
  sa_note = (
      f" ShareAlike notice: as an adaptation of a {label} work, ShareAlike "
      f"obligations under {label} ({canonical_url}) apply."
      if req_sa else ""
  )
  src_bits = [
      f"{abs_url} (`{id_ver}`)" if abs_url else f"`{id_ver}`",
      *([f"DOI: https://doi.org/{doi}"] if doi else []),
      *([journal_ref] if journal_ref else []),
  ]
  has_legal = bool(legalcode_url and legalcode_url != canonical_url)
  lic_urls = f"{canonical_url}, legal code: {legalcode_url}" if has_legal else canonical_url
  readme_md = "\n".join([
      "## Source & Attribution",
      "",
      f"- **Title**: *{c_title}*",
      f"- **Author(s)**: {c_authors}",
      f"- **Copyright**: {copyright_md}",
      f"- **Source**: {'; '.join(src_bits)}",
      f"- **Source Paper License**: {full_name} ({lic_urls})",
      f"- **Disclaimer of Warranties**: Provided as-is without warranties of any kind ({sec_ref}see {legalcode_url}).",
      (
          "- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an "
          f"AI-generated mathematical formalization adapted from the source preprint.{sa_note} "
          "No endorsement by or affiliation with the original authors or copyright holders is implied."
      ),
  ])

  src_ref = f"{id_paren}, {abs_url}" if abs_url else id_paren
  doi_ref = f", DOI: https://doi.org/{doi}" if doi else ""
  legal_part = f" (see {legalcode_url})" if has_legal else ""
  target = readme_rel or "README.md"
  lead = f'Adapted (AI-generated Lean 4 formalization) from: {c_authors}, "{c_title}", {src_ref}{doi_ref}.'
  if req_attr:
    lic_lbl = f"{label} (ShareAlike)" if req_sa else label
    sa_cl = f" (ShareAlike terms of {label} apply)" if req_sa else ""
    sentences = [
        lead,
        f"{copyright_lean}, licensed under {lic_lbl} ({canonical_url}), provided without warranties{legal_part}.",
        f"Modifications: mathematical statements and proofs translated and formalized in Lean 4{sa_cl}; "
        f"no endorsement by the original authors is implied. See {target}.",
    ]
  else:
    sentences = [
        lead,
        f"{copyright_lean}, provided without warranties{legal_part}. Modifications: formalized in Lean 4; "
        f"no endorsement by the original authors is implied. See {target}.",
    ]
  return _wrap_lean_comment_lines(sentences), readme_md


def _save_formalization_yaml(
    fyaml_path: Path, slug: str, meta: ArxivMetadata, *,
    fallback_title: str = "", fallback_authors: str | Sequence[str] = "", force: bool = False,
) -> Path:
  """Writes validated `v0.4` `formalization.yaml`, merging curated fields unless `force=True`."""
  authors = meta.resolved_authors_list() or (
      formalization_yaml.split_authors_to_list(fallback_authors) if fallback_authors else []
  )
  raw_lu = meta.license_url if meta.license_url.lower().startswith(("http://", "https://")) else ""
  record: Mapping[str, object] = formalization_yaml.build_formalization_record(
      slug=slug,
      title=meta.title or fallback_title or slug,
      authors=authors,
      raw_license=meta.license_spdx or ("" if raw_lu else meta.license_url),
      license_url=raw_lu,
      source_category=meta.source_category,
      source_id=meta.source_id,
      url=meta.source_url,
      year=meta.year,
      arxiv_id=meta.arxiv_id,
      arxiv_version=meta.staged_version.strip() if meta.arxiv_id else "",
      submitted_date=meta.submitted_date,
      updated_date=meta.updated_date,
      doi=meta.doi,
      venue=meta.journal_ref,
      arxiv_categories=meta.categories,
  )
  if not force and fyaml_path.is_file():
    try:
      existing = formalization_yaml.load_formalization_yaml_file(fyaml_path)
    except (OSError, formalization_yaml.FormalizationYamlError):
      existing = None
    if isinstance(existing, Mapping):
      record = formalization_yaml.merge_curated_formalization_fields(record, existing)
  payload = formalization_yaml.dump_formalization_yaml(record, validate=True, require_landed_clean=False).encode("utf-8")
  return safe_write_bytes(fyaml_path.parent, fyaml_path.name, payload)


def _scan_existing_intake_files(dest_dir: Path, intake_dir: Path) -> list[str]:
  seen: set[Path] = set()
  found: list[str] = []
  for d in (intake_dir, dest_dir):
    if not d.is_dir():
      continue
    for p in sorted(d.rglob("*")):
      if (
          p.is_file() and p.suffix.lower() != ".tex"
          and p.name.lower() not in BLOCKED_ARCHIVE_METADATA_LOWER
          and not any(pt.startswith(".") for pt in p.relative_to(d).parts)
          and (rp := p.resolve()) not in seen
      ):
        seen.add(rp)
        found.append(str(rp))
  return found


def _finalize_staged_manifest(
    repo_root: Path, slug: str, dest_dir: Path, intake_dir: Path,
    intake_files: list[str], effective_arxiv_id: str, meta: ArxivMetadata | None,
    explicit_title: str = "", *, persist_metadata: bool = True,
    force: bool = False, offline: bool = False, standalone: bool = False,
) -> dict[str, object]:
  """Persists canonical `formalization.yaml` when requested and builds the JSON manifest."""
  rel_tex, main_tex, auto_title, auto_authors = detect_main_tex_and_metadata(dest_dir, repo_root)
  fyaml_path = _paper_formalization_yaml_path(repo_root, slug, standalone=standalone, dest_dir=dest_dir)
  raw_lic = (meta.license_url or meta.license_spdx) if meta else ""
  if persist_metadata and meta and raw_lic and (dest_dir.is_dir() or intake_dir.is_dir()):
    _save_formalization_yaml(
        fyaml_path, slug, meta, fallback_title=explicit_title or auto_title,
        fallback_authors=auto_authors, force=force,
    )

  is_dot = standalone or dest_dir.name == ".source"
  readme_rel = "README.md"
  base_id = (meta.arxiv_id if meta else "") or strip_arxiv_version(effective_arxiv_id)
  staged_ver = (meta.staged_version if meta else "") or extract_arxiv_version(effective_arxiv_id)
  latest_ver = (meta.latest_version if meta else "").lower()
  ver_warn = (
      f"Staged arXiv:{base_id or slug}{staged_ver} differs from latest {latest_ver}; "
      f"prefer staging {latest_ver} or explicitly disclose arXiv:{base_id or slug}{staged_ver} in {readme_rel}."
      if (staged_ver and latest_ver and staged_ver.lower() != latest_ver) else None
  )
  lic_attr = describe_license_attribution(meta.license_url) if (meta and meta.license_url) else None
  copyright_line = extract_supplied_copyright(
      [p if (p := Path(r)).is_absolute() else (repo_root / r) for r in rel_tex]
  )
  m_title = meta.title if meta else ""
  m_authors = meta.authors if meta else ""
  lean_hdr, readme_md = build_attribution_templates(
      slug=slug, arxiv_id=base_id, staged_version=staged_ver,
      title=explicit_title or m_title or auto_title or slug,
      authors=m_authors or auto_authors, license_attr=lic_attr,
      supplied_copyright=copyright_line,
      submitted_date=meta.submitted_date if meta else "",
      updated_date=meta.updated_date if meta else "",
      doi=meta.doi if meta else "", journal_ref=meta.journal_ref if meta else "",
      readme_rel=readme_rel,
  )

  resolved_spdx: str | None = None
  if meta and raw_lic:
    try:
      lu = meta.license_url if meta.license_url.lower().startswith(("http://", "https://")) else ""
      resolved_spdx = formalization_yaml.normalize_license_to_v04(
          meta.license_spdx or ("" if lu else meta.license_url), license_url=lu
      )
    except formalization_yaml.FormalizationYamlError:
      resolved_spdx = str(lic_attr["spdx"]) if lic_attr and lic_attr.get("spdx") else None

  all_intake = intake_files or (_scan_existing_intake_files(dest_dir, intake_dir) if not rel_tex else [])
  fyaml_cand = next((p for p in (fyaml_path, dest_dir / FORMALIZATION_YAML_FILENAME) if p.is_file()), None)
  src_rel = _rel_or_posix(dest_dir, repo_root)
  manifest: dict[str, object] = {
      "slug": slug,
      "formalization_yaml": _rel_or_posix(fyaml_cand, repo_root) if fyaml_cand else None,
      "arxiv_id": base_id or effective_arxiv_id or None,
      "staged_version": staged_ver or None,
      "latest_version": (meta.latest_version or None) if meta else None,
      "version_warning": ver_warn,
      "license": (meta.license_url or resolved_spdx or None) if meta else None,
      "license_spdx": resolved_spdx,
      "license_redistribution": classify_license_redistribution(raw_lic) if raw_lic else None,
      "license_attribution": lic_attr,
      "lean_attribution_header": lean_hdr,
      "readme_attribution_markdown": readme_md,
      "doi": (meta.doi or None) if meta else None,
      "journal_ref": (meta.journal_ref or None) if meta else None,
      "supplied_copyright": copyright_line,
      "categories": list(meta.categories) if meta else [],
      "submitted_date": (meta.submitted_date or None) if meta else None,
      "updated_date": (meta.updated_date or None) if meta else None,
      "lean_namespace": f"Papers.{lean_ident_segment(slug)}",
      "lean_dir": f"Papers/{slug}",
      "paper_meta_dir": "." if is_dot else f"Papers/{slug}",
      "source_dir": src_rel,
      "tex_files": rel_tex,
      "main_tex": main_tex or f"{src_rel}/main.tex",
      "uncompiled_post_end_document": detect_post_end_document_content(dest_dir, repo_root),
      "title": explicit_title or auto_title or m_title or slug,
      "authors": auto_authors or m_authors,
      "authors_list": (
          meta.resolved_authors_list() if meta and (meta.authors_list or meta.authors)
          else formalization_yaml.split_authors_to_list(auto_authors)
      ),
      "needs_transcription": not rel_tex,
      "intake_files": [_rel_or_posix(Path(p), repo_root) for p in all_intake],
      **({"offline": True} if offline else {}),
  }
  return manifest


def _is_staged_arxiv_stale(pin: str, cached_ver: str, latest_ver: str) -> bool:
  if pin:
    return bool(cached_ver and cached_ver.lower() != pin.lower())
  _vnum = lambda v: int(m.group(1)) if (m := re.match(r"^v([1-9]\d*)$", (v or "").strip(), re.I)) else None
  if (latest_n := _vnum(latest_ver)) is None:
    return False
  staged_n = _vnum(cached_ver)
  return (latest_n > 1) if staged_n is None else (staged_n < latest_n)


def build_arg_parser() -> argparse.ArgumentParser:
  ap = argparse.ArgumentParser(description=__doc__)
  ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent, help="Work package or repository root.")
  ap.add_argument("--out-dir", type=Path, default=None, help="Explicit directory to stage into or inspect (e.g. `<work>/.source`).")
  ap.add_argument("--arxiv", default="", help="arXiv ID or URL (e.g. '2407.14091').")
  ap.add_argument("--input", action="append", default=[], help="Local file, archive, or directory (repeatable).")
  ap.add_argument("--stdin", action="store_true", help="Read LaTeX/math source from stdin.")
  ap.add_argument("--slug", default="", help="Explicit work slug.")
  ap.add_argument("--title", default="", help="Optional title override or snippet title.")
  ap.add_argument("--author", action="append", default=[], metavar="NAME", help="Source author (repeatable).")
  ap.add_argument("--year", type=int, default=None, help="Publication or submission year (-4000..2100, non-zero; negative for BCE).")
  ap.add_argument("--doi", default="", help="Canonical DOI (e.g. `10.1007/...`).")
  ap.add_argument("--wrap-tex", action="store_true", help="Wrap LaTeX snippets lacking \\documentclass in an article template.")
  ap.add_argument("--force", action="store_true", help="Overwrite existing staged source.")
  ap.add_argument("--offline", action="store_true", help="Disable network access and writes (auto on FORMAL_PAPERS_NO_PUSH=1).")
  ap.add_argument("--print-attribution", action="store_true", help="Print CC BY/CC0 Lean header and README `## Source & Attribution` block.")
  return ap


def main(argv: list[str] | None = None) -> int:
  parser = build_arg_parser()
  args = parser.parse_args(argv)

  dir_arg = args.out_dir
  explicit_dir = dir_arg.expanduser().resolve() if dir_arg is not None else None

  repo_root = args.repo_root.resolve()
  if explicit_dir is not None and explicit_dir.name == ".source" and args.repo_root == parser.get_default("repo_root"):
    repo_root = explicit_dir.parent

  offline = bool(args.offline or os.environ.get("FORMAL_PAPERS_NO_PUSH", "").strip() == "1")
  fetch_id = derived_slug = ""
  if args.arxiv:
    fetch_id, derived_slug = parse_arxiv_spec(args.arxiv)
  elif args.input:
    derived_slug = sanitize_slug(re.sub(r"\.(tar\.gz|tgz|tar|zip|gz|tex|pdf|md|txt)$", "", Path(args.input[0]).name, flags=re.I))
  elif args.stdin:
    derived_slug = sanitize_slug(args.title or "inline-math")
  elif explicit_dir is not None:
    derived_slug = _infer_standalone_slug(explicit_dir.parent) if explicit_dir.name == ".source" else sanitize_slug(explicit_dir.name)
  elif _is_standalone_work_root(repo_root):
    derived_slug = _infer_standalone_slug(repo_root)

  if not (slug := sanitize_slug(args.slug) if args.slug else derived_slug):
    parser.error("Provide --arxiv, --input, --stdin, --slug, or --out-dir (or a standalone --repo-root).")

  standalone = (
      (explicit_dir is not None and explicit_dir.name == ".source")
      or (explicit_dir is None and _is_standalone_work_root(repo_root, slug))
  )
  papers_src = (repo_root / "source/Papers").resolve()
  intake_root = (repo_root / ".lake/intake").resolve()
  if not offline:
    if explicit_dir is None and not standalone:
      papers_src.mkdir(parents=True, exist_ok=True)
    intake_root.mkdir(parents=True, exist_ok=True)

  def _repo_pair(s: str) -> tuple[Path, Path]:
    return verify_within_directory(papers_src, papers_src / s), verify_within_directory(intake_root, intake_root / s)

  if (
      explicit_dir is None and not standalone and args.slug
      and not (args.arxiv or args.input or args.stdin or args.force)
      and not _has_staged_files(*_repo_pair(slug))
  ):
    try:
      if (alt := parse_arxiv_spec(args.slug)[1]) and _has_staged_files(*_repo_pair(alt)):
        slug = alt
    except ValueError:
      pass

  dest_dir = explicit_dir or ((repo_root / ".source").resolve() if standalone else _repo_pair(slug)[0])
  intake_dir = intake_root if (standalone and explicit_dir is None) else verify_within_directory(intake_root, intake_root / slug)
  already_staged = _has_staged_files(dest_dir, intake_dir)
  inferred_id = fetch_id or formalization_yaml.infer_arxiv_id_from_slug(slug)
  has_fyaml = _paper_formalization_yaml_path(repo_root, slug, standalone=standalone, dest_dir=dest_dir).is_file()
  meta = None if (args.force and not offline) else _load_cached_arxiv_metadata(
      dest_dir, inferred_id, repo_root=repo_root, slug=slug, standalone=standalone
  )

  has_cli_meta = bool(args.author or args.year is not None or args.doi)
  if has_cli_meta:
    base_m = meta or ArxivMetadata(strip_arxiv_version(inferred_id), args.title, "", (), "", "", "")
    cli_au = tuple(formalization_yaml.split_authors_to_list(args.author)) if args.author else base_m.authors_list
    meta = _apply_env_source_license(dataclasses.replace(
        base_m, title=args.title or base_m.title, authors=", ".join(cli_au) if cli_au else base_m.authors,
        authors_list=cli_au, year=args.year if args.year is not None else base_m.year, doi=args.doi or base_m.doi,
    ), inferred_id)

  eff_arxiv_id = (
      meta.arxiv_id if (
          meta
          and meta.source_category in (
              "journals",
              "books",
              "other",
          )
          and not args.arxiv
      )
      else (inferred_id or (meta.arxiv_id if meta else ""))
  )
  ver_pin = extract_arxiv_version(fetch_id) if args.arxiv else ""
  if ver_pin and not re.fullmatch(r"v[1-9]\d*", ver_pin, flags=re.I):
    print(f"ERROR: Invalid arXiv version {ver_pin!r} in {args.arxiv!r} (expected `v<N>` with N >= 1).", file=sys.stderr)
    return 2
  marker_ver = ""
  if (ver_marker := dest_dir / ".arxiv_version").is_file():
    cand = ver_marker.read_text(encoding="utf-8", errors="replace").strip().lower()
    if re.fullmatch(r"v[1-9]\d*", cand):
      marker_ver = cand
  if meta and not meta.staged_version and marker_ver and not (args.force and not offline):
    meta = dataclasses.replace(meta, staged_version=marker_ver)
  prev_ver = (meta.staged_version if meta else "") or marker_ver
  fetched_remote = False

  if eff_arxiv_id and not offline and (
      args.force or (bool(args.arxiv) and not ver_pin) or meta is None
      or not (meta.license_url or meta.license_spdx) or (not has_fyaml and not has_cli_meta)
  ):
    fetched = fetch_arxiv_metadata(eff_arxiv_id)
    if prev_ver and not args.force and not ver_pin:
      fetched = dataclasses.replace(fetched, staged_version=prev_ver)
    if has_cli_meta and meta is not None and meta.doi:
      fetched = dataclasses.replace(fetched, doi=meta.doi)
    meta = _apply_env_source_license(fetched, eff_arxiv_id)
    fetched_remote = True

  if meta and ((meta.license_url or meta.license_spdx) or (eff_arxiv_id and not offline)):
    try:
      validate_arxiv_license(
          meta.license_url or meta.license_spdx,
          meta.arxiv_id or eff_arxiv_id or slug,
          year=meta.year,
          source_category=meta.source_category or ("arxiv" if eff_arxiv_id else ""),
          has_arxiv=bool(eff_arxiv_id or meta.arxiv_id or args.arxiv or meta.source_category == "arxiv" or slug.lower().startswith("arxiv-")),
      )
    except DisallowedLicenseError as exc:
      print(f"ERROR: {exc}", file=sys.stderr)
      return 2

  stale_refresh = (
      not offline and not args.force and already_staged and bool(eff_arxiv_id and args.arxiv)
      and _is_staged_arxiv_stale(ver_pin, prev_ver, meta.latest_version if meta else "")
  )
  raw_bundle: bytes | None = None
  dl_id = fetch_id or strip_arxiv_version(eff_arxiv_id)
  if args.arxiv and dl_id and (args.force or not already_staged or stale_refresh):
    if offline:
      print(
          f"ERROR: {_rel_or_posix(dest_dir, repo_root)}/ is not staged locally and "
          "network downloads are disabled in offline / FORMAL_PAPERS_NO_PUSH=1 mode.",
          file=sys.stderr,
      )
      return 2
    dl_ver = extract_arxiv_version(dl_id) or (
        meta.latest_version.lower()
        if meta and re.fullmatch(r"v[1-9]\d*", meta.latest_version or "", flags=re.I)
        else ""
    )
    if not dl_ver or not re.fullmatch(r"v[1-9]\d*", dl_ver, flags=re.I):
      print(
          f"ERROR: Could not determine verified arXiv version (`v<N>`) for `{strip_arxiv_version(dl_id)}`; "
          f"pass an explicit version such as `--arxiv {strip_arxiv_version(dl_id)}v1`.",
          file=sys.stderr,
      )
      return 2
    dl_id = f"{strip_arxiv_version(dl_id)}{dl_ver.lower()}"
    raw_bundle = download_arxiv_eprint(dl_id)

  if (args.force or stale_refresh) and not offline:
    for d in (dest_dir, intake_dir):
      if d.exists():
        shutil.rmtree(d)

  intake_files: list[str] = []
  if raw_bundle is not None:
    intake_files.extend(unpack_bytes_bundle(raw_bundle, dest_dir, intake_dir)[1])
    if meta and (rver := extract_arxiv_version(dl_id) or meta.latest_version):
      if meta.staged_version != rver:
        meta = dataclasses.replace(meta, staged_version=rver)
      if dest_dir.is_dir() and re.fullmatch(r"v[1-9]\d*", rver, flags=re.I):
        safe_write_bytes(dest_dir, ".arxiv_version", f"{rver.lower()}\n".encode("utf-8"))

  for raw_in in args.input:
    intake_files.extend(stage_local_input(Path(raw_in).expanduser(), dest_dir, intake_dir, args.wrap_tex, args.title))

  if args.stdin:
    if not (stdin_text := sys.stdin.read()).strip():
      raise ValueError("--stdin specified, but standard input was empty.")
    if _is_full_tex(stdin_text):
      safe_write_bytes(dest_dir, "main.tex", stdin_text.encode("utf-8"))
    elif args.wrap_tex or "\\" in stdin_text:
      safe_write_bytes(dest_dir, "main.tex", wrap_latex_document(stdin_text, args.title or slug).encode("utf-8"))
    else:
      intake_files.append(str(safe_write_bytes(intake_dir, "notes.txt", stdin_text.encode("utf-8"))))

  persist = (
      not offline
      and (explicit_dir is None or explicit_dir.name == ".source")
      and bool(fetched_remote or raw_bundle is not None or args.input or args.stdin or has_cli_meta or has_fyaml)
  )
  try:
    manifest = _finalize_staged_manifest(
        repo_root, slug, dest_dir, intake_dir, intake_files, eff_arxiv_id,
        meta, args.title, persist_metadata=persist, force=args.force,
        offline=offline, standalone=standalone,
    )
  except formalization_yaml.FormalizationYamlError as exc:
    print(f"ERROR: {exc}", file=sys.stderr)
    return 2
  if stale_refresh:
    manifest["refreshed_from_version"] = prev_ver or "unverified"

  if args.print_attribution:
    lic_attr = manifest.get("license_attribution")
    attr_d = lic_attr if isinstance(lic_attr, dict) else {}
    label = attr_d.get("label") or manifest.get("license") or "unknown (no local license metadata)"
    print(f"# slug: {slug} | license: {label} | requires_attribution: {bool(attr_d.get('requires_attribution'))}")
    if lean_hdr := manifest.get("lean_attribution_header"):
      lean_dir = f"Papers/{re.sub(r'[^a-zA-Z0-9]+', '_', slug)}" if standalone else f"Papers/{slug}"
      print(f"\n# Paste immediately after `module` in every {lean_dir}/**/*.lean (all lines <= 100 cols):\n\n{lean_hdr}")
    else:
      print("\n# Non-CC or unknown license: do NOT add a Creative Commons attribution block to `.lean` files.")
    if readme_md := manifest.get("readme_attribution_markdown"):
      print(f"\n# Paste near the top of {'README.md' if standalone else f'Papers/{slug}/README.md'}:\n\n{readme_md}")
    return 0
  print(json.dumps(manifest, indent=2))
  return 0


if __name__ == "__main__":
  sys.exit(main())
