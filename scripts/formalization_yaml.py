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

"""Stdlib-only `formalization.yaml` (`v0.4`) codec, normalizer, and validator.

Provides deterministic YAML serialization, zero-dependency YAML 1.2 subset parsing,
official `mathlib-initiative/formalization.yaml` `v0.4` JSON Schema validation
(`scripts/schema/formalization.v0.4.schema.json`), and strict Formal Papers `v0.4`
profile checks (canonical license allowlist, list-typed UTF-8 `authors`, mojibake
and internal-field rejection, and `CC-BY*` attribution checks).
"""

from __future__ import annotations

import argparse
from collections.abc import Collection, Mapping, Sequence
import datetime
import functools
import html
import json
from pathlib import Path
import re
import sys
from typing import Any
import unicodedata
import urllib.parse

SCHEMA_VERSION = "v0.4"
UPSTREAM_DISPATCHER_SCHEMA_URL = (
    "https://raw.githubusercontent.com/mathlib-initiative/"
    "formalization.yaml/main/schema/formalization.schema.json"
)
VENDORED_SCHEMA_PATH = (
    Path(__file__).resolve().parent / "schema" / "formalization.v0.4.schema.json"
)
FORMALIZATION_YAML_FILENAME = "formalization.yaml"

# Exact 17-value canonical source license allowlist for Formal Papers `v0.4`.
CANONICAL_SOURCE_LICENSES: tuple[str, ...] = (
    "CC-BY-4.0", "CC-BY-3.0", "CC0-1.0", "CC-PDDC", "CC-PDM-1.0",
    "Apache-2.0", "MIT", "LicenseRef-PublicDomain",
    "CC-BY-SA-4.0", "CC-BY-SA-3.0", "CC-BY-NC-4.0", "CC-BY-NC-SA-4.0",
    "CC-BY-NC-ND-4.0", "CC-BY-ND-4.0",
    "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "LicenseRef-arXiv-assumed-1991-2003",
    "LicenseRef-AllRightsReserved",
)
# Extended legacy/permissive SPDX identifiers (older CC 2.5/2.0/1.0 and BSD variants).
EXTENDED_CANONICAL_SOURCE_LICENSES: tuple[str, ...] = (
    "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0", "CC-BY-SA-2.5", "CC-BY-SA-2.0",
    "CC-BY-NC-3.0", "CC-BY-NC-2.5", "CC-BY-NC-2.0",
    "CC-BY-NC-SA-3.0", "CC-BY-NC-SA-2.5", "CC-BY-NC-SA-2.0",
    "CC-BY-NC-ND-3.0", "CC-BY-NC-ND-2.5", "CC-BY-NC-ND-2.0",
    "CC-BY-ND-3.0", "CC-BY-ND-2.5", "CC-BY-ND-2.0",
    "BSD-2-Clause", "BSD-3-Clause", "0BSD",
)
CANONICAL_KNOWN_LICENSES: frozenset[str] = frozenset(
    (*CANONICAL_SOURCE_LICENSES, *EXTENDED_CANONICAL_SOURCE_LICENSES)
)
APACHE2_EXPORT_ELIGIBLE_LICENSES: frozenset[str] = frozenset({
    "CC-BY-4.0", "CC-BY-3.0", "CC-BY-2.5", "CC-BY-2.0", "CC-BY-1.0",
    "CC0-1.0", "CC-PDDC", "CC-PDM-1.0", "Apache-2.0", "MIT",
    "BSD-2-Clause", "BSD-3-Clause", "0BSD", "LicenseRef-PublicDomain",
})

# Conservative US copyright cutoff (`1930` inclusive): strictly pre-1931 only.
PRE_1931_PUBLIC_DOMAIN_MAX_YEAR = 1930

CC_ATTRIBUTION_LICENSES: frozenset[str] = frozenset(
    lic for lic in CANONICAL_KNOWN_LICENSES if lic.startswith("CC-BY-")
)
CC_SHARE_ALIKE_LICENSES: frozenset[str] = frozenset(
    lic for lic in CC_ATTRIBUTION_LICENSES if "-SA-" in lic
)
CC_NON_COMMERCIAL_LICENSES: frozenset[str] = frozenset(
    lic for lic in CC_ATTRIBUTION_LICENSES if "-NC-" in lic
)
ALLOWED_INTAKE_LICENSES: frozenset[str] = (
    APACHE2_EXPORT_ELIGIBLE_LICENSES
    | CC_SHARE_ALIKE_LICENSES
    | frozenset(lic for lic in CC_ATTRIBUTION_LICENSES if lic.startswith("CC-BY-ND-"))
    | frozenset({
        "LicenseRef-arXiv-nonexclusive-distrib-1.0",
        "LicenseRef-arXiv-assumed-1991-2003",
    })
)

_CC_KIND_VERSIONS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("BY", ("4.0", "3.0", "2.5", "2.0", "1.0")),
    ("BY-SA", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC-SA", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-NC-ND", ("4.0", "3.0", "2.5", "2.0")),
    ("BY-ND", ("4.0", "3.0", "2.5", "2.0")),
)
CANONICAL_LICENSE_URLS: dict[str, str] = {
    **{
        f"CC-{kind}-{ver}": f"https://creativecommons.org/licenses/{kind.lower()}/{ver}/"
        for kind, vers in _CC_KIND_VERSIONS
        for ver in vers
    },
    "CC0-1.0": "https://creativecommons.org/publicdomain/zero/1.0/",
    "CC-PDDC": "https://creativecommons.org/licenses/publicdomain/",
    "CC-PDM-1.0": "https://creativecommons.org/publicdomain/mark/1.0/",
    "Apache-2.0": "https://www.apache.org/licenses/LICENSE-2.0",
    "MIT": "https://opensource.org/licenses/MIT",
    "BSD-2-Clause": "https://opensource.org/licenses/BSD-2-Clause",
    "BSD-3-Clause": "https://opensource.org/licenses/BSD-3-Clause",
    "0BSD": "https://opensource.org/license/0bsd",
    "LicenseRef-arXiv-nonexclusive-distrib-1.0": (
        "https://arxiv.org/licenses/nonexclusive-distrib/1.0/"
    ),
    "LicenseRef-arXiv-assumed-1991-2003": "https://arxiv.org/licenses/assumed-1991-2003/",
}

CANONICAL_SOURCE_TYPES: tuple[str, ...] = ("article", "book", "other")
CANONICAL_SOURCE_CATEGORIES: tuple[str, ...] = (
    "arxiv",
    "journals",
    "books",
    "other",
)
CANONICAL_SOURCE_RELATIONSHIPS: tuple[str, ...] = (
    "formalizes", "adapts", "independently-proves", "background", "other",
)
CANONICAL_AUTHOR_ENDORSEMENTS: tuple[str, ...] = (
    "participated", "endorsed", "no-response", "not-contacted", "declined", "n/a", "other",
)
CANONICAL_RELATED_RELATIONSHIPS: tuple[str, ...] = (
    "builds-on", "adapts", "independent", "supersedes", "other",
)
CANONICAL_AUTOMATION_METHODS: tuple[str, ...] = (
    "manual", "copilot", "agent", "autonomous", "other",
)
CANONICAL_REVIEW_STATUSES: tuple[str, ...] = (
    "unchecked", "agent-reviewed", "self-assessed", "peer-reviewed", "author-verified", "other",
)
CANONICAL_REPOSITORY_ROLES: tuple[str, ...] = ("substantive-development", "thin-wrapper")

DEFAULT_PROJECT_AUTHORS: tuple[str, ...] = ("Google DeepMind",)
DEFAULT_PROJECT_LICENSE = "Apache-2.0"
DEFAULT_AUTOMATION_MODELS: tuple[str, ...] = ("Gemini 4",)
DEFAULT_RELATED_FORMALIZATIONS: tuple[dict[str, str], ...] = (
    {"id": "https://github.com/google-deepmind/formal-papers", "relationship": "builds-on"},
    {"id": "https://github.com/leanprover-community/mathlib4", "relationship": "builds-on"},
    {"id": "https://github.com/TauCetiProject/TauCeti", "relationship": "builds-on"},
)
MIN_SOURCE_YEAR = -4000  # Negative integers denote BCE years (0 is disallowed).
MIN_ISO_DATE_YEAR = 1500
MAX_SOURCE_YEAR = 2100
ASSUMED_PRE_2004_CUTOFF = "2004-02-01"

FORBIDDEN_INTERNAL_KEYS: frozenset[str] = frozenset({
    "main_tex", "apache2_release_eligible", "license_notes", "canonical_year_note",
    "override_reason", "exclude_reason", "paper_license_override",
    "paper_license_override_spdx", "paper_license_override_raw", "triage_bucket",
    "quarantined", "withdrawn", "held_pending_clarification", "protected_from_prune",
    "unit_id", "tarball_path", "staged_version", "latest_version", "latest_size",
    "latest_source_type", "staged_tex_language", "license_redistribution",
    "license_attribution", "lean_attribution_header", "readme_attribution_markdown",
    "tex_files", "intake_files", "prior_dir", "source_dir", "lean_dir", "paper_meta_dir",
})
FORBIDDEN_INTERNAL_KEY_PREFIXES: tuple[str, ...] = (
    "internal_", "cns_", "borg_", "worker_", "s3_", "gcs_",
)

# Closed key allowlists (in canonical serialization order) for Formal Papers `v0.4`.
_PATH_KEY_ORDERS: dict[tuple[str, ...], tuple[str, ...]] = {
    (): (
        "version", "project", "repository", "sources", "classification",
        "related_formalizations", "automation", "status", "fidelity",
        "review", "alignment", "acknowledgements",
    ),
    ("project",): (
        "name", "description", "authors", "responsible_maintainers",
        "license", "url", "lean_toolchain",
    ),
    ("repository",): ("role", "substantive_formalization"),
    ("repository", "substantive_formalization"): ("id", "revision"),
    ("sources", "[]"): (
        "title", "authors", "contributors", "id", "type", "relationship",
        "license", "license_url", "author_endorsement", "year", "url",
        "source_category", "arxiv", "arxiv_version", "submitted_date",
        "updated_date", "doi", "isbn", "venue", "language", "location", "note",
    ),
    ("sources", "[]", "contributors", "[]"): ("name", "role"),
    ("classification",): ("arxiv", "msc2020"),
    ("related_formalizations", "[]"): ("id", "name", "relationship", "url", "note"),
    ("automation",): ("methods", "spend_usd", "notes"),
    ("automation", "methods", "[]"): (
        "method", "models", "framework", "tool_setup", "cost", "prompting_notes",
    ),
    ("automation", "methods", "[]", "cost"): ("wall_time", "spend_usd", "hardware"),
    ("status",): (
        "scope", "axioms", "sorry_count", "sorry_in_definitions", "main_results",
    ),
    ("status", "main_results", "[]"): (
        "declaration", "file", "sorry_count", "comparator_config", "literature_dependencies",
    ),
    ("status", "main_results", "[]", "literature_dependencies", "[]"): ("statement", "source"),
    ("fidelity",): ("divergences",),
    ("review",): ("status", "reviewers", "notes"),
}

_HTTP_URL_RE = re.compile(r"^https?://[^\s<>\"'`]+$")
_ARXIV_ID_RE = re.compile(r"^(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})$")
_ARXIV_VERSION_RE = re.compile(r"^v[1-9]\d*$")
_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_DOI_RE = re.compile(r"^10\.\d{4,9}/[^\s<>\"',;]+(?:[\s,;]+10\.\d{4,9}/[^\s<>\"',;]+)*$")
_ISBN_RE = re.compile(r"^(?:97[89][- ]?)?[0-9][- 0-9]{7,15}[0-9Xx]$")
_LANGUAGE_RE = re.compile(r"^[a-z]{2,3}(?:-[A-Za-z0-9]{2,8})*$")
_ARXIV_DOTTED_CATEGORY_RE = re.compile(
    r"^(?:math|cs|stat|q-bio|q-fin|econ|eess|physics|astro-ph|cond-mat|nlin)"
    r"\.[A-Za-z-]{2,16}$"
)
_ARXIV_DOTLESS_ARCHIVES: frozenset[str] = frozenset({
    # Active dotless archives.
    "gr-qc", "hep-ex", "hep-lat", "hep-ph", "hep-th", "math-ph",
    "nucl-ex", "nucl-th", "quant-ph",
    # Top-level archives that appear without subcategory on legacy records.
    "astro-ph", "cond-mat", "nlin", "physics", "q-bio",
    # Historical pre-2007 dotless archives.
    "acc-phys", "adap-org", "alg-geom", "ao-sci", "atom-ph", "bayes-an",
    "chao-dyn", "chem-ph", "cmp-lg", "comp-gas", "dg-ga", "funct-an",
    "mtrl-th", "patt-sol", "plasm-ph", "q-alg", "solv-int", "supr-con",
})
_ARXIV_CATEGORY_RE = re.compile(
    r"^(?:"
    + _ARXIV_DOTTED_CATEGORY_RE.pattern[1:-1]
    + r"|"
    + "|".join(re.escape(a) for a in sorted(_ARXIV_DOTLESS_ARCHIVES))
    + r")$"
)
_MSC2020_RE = re.compile(r"^\d{2}(?:-\d{2}|[A-Z](?:\d{2}|xx|XX))?$")
_PLACEHOLDER_AUTHOR_RE = re.compile(
    r"^(?:unknown(?:\s+authors?)?|tbd|tba|todo|n/?a|none|anonymous|arxiv(?:\.org)?|"
    r"the\s+authors?|author(?:\(s\)|s)?|\?+|-+)$",
    re.IGNORECASE,
)
_SORRY_TOKEN_RE = re.compile(r"\b(?:sorry|admit)\b")
_FORBIDDEN_CTRL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]")

# UTF-8-as-Latin-1 / cp1252 / cp1251 mojibake patterns.
_CONT_CLASS = (
    "[\x80-\xbf\u0152\u0153\u0160\u0161\u0178\u017d\u017e\u0192\u02c6\u02dc"
    "\u2013\u2014\u2018\u2019\u201a\u201c\u201d\u201e\u2020\u2021"
    "\u2022\u2026\u2030\u2039\u203a\u20ac\u2122]"
)
_MOJIBAKE_LATIN1_RE = re.compile(
    rf"(?:[\xc2\xc3\xc4\xc5\xc6\xce\xcf\xd0\xd1]{_CONT_CLASS}"
    rf"|\xe2[\u20ac\u02c6\u2030\u0160\u2020\u2021\x80-\x9f]{_CONT_CLASS}"
    rf"|[\xe3-\xe9]{_CONT_CLASS}{_CONT_CLASS})"
)
_MOJIBAKE_CP1251_RE = re.compile(
    r"(?:\u0420[\u0400-\u043f\u0450-\u045f\u0090-\u00bf\u2018-\u203a\u2116]"
    r"|\u0421[\u0400-\u040f\u0440-\u045f\u0080-\u008f\u2018-\u203a]){3,}"
)


class FormalizationYamlError(ValueError):
  """Raised when YAML parsing, normalization, or schema validation fails."""


def _collapse_ws(val: str) -> str:
  return re.sub(r"\s+", " ", (val or "").strip())


def _is_nonempty_str(val: Any) -> bool:
  return isinstance(val, str) and bool(val.strip())


def _is_strict_int(val: Any) -> bool:
  return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_number(val: Any) -> bool:
  return isinstance(val, (int, float)) and not isinstance(val, bool)


def _is_forbidden_internal_key(key: str) -> bool:
  kl = key.strip().lower()
  return kl in FORBIDDEN_INTERNAL_KEYS or kl.startswith(FORBIDDEN_INTERNAL_KEY_PREFIXES)


def _find_mojibake(text: str) -> str | None:
  if "\ufffd" in text:
    return "U+FFFD replacement character"
  if m := _FORBIDDEN_CTRL_RE.search(text):
    return f"control character U+{ord(m.group(0)):04X}"
  if m := _MOJIBAKE_LATIN1_RE.search(text):
    return f"UTF-8/Latin-1-cp1252 mojibake {m.group(0)!r}"
  if m := _MOJIBAKE_CP1251_RE.search(text):
    return f"UTF-8/cp1251 double-encoded Cyrillic mojibake {m.group(0)!r}"
  return None


# ---------------------------------------------------------------------------
# License normalization & policy helpers
# ---------------------------------------------------------------------------

_LICENSE_CANONICAL_LOWER: dict[str, str] = {
    lic.lower(): lic for lic in sorted(CANONICAL_KNOWN_LICENSES)
}
_LICENSE_ALIAS_MAP: dict[str, str] = {
    **_LICENSE_CANONICAL_LOWER,
    **{
        alias: f"CC-{kind}-{ver}"
        for kind, vers in _CC_KIND_VERSIONS
        for ver in vers
        for alias in (
            f"cc {kind.lower()} {ver}",
            f"cc {kind.lower().replace('-', ' ')} {ver}",
            f"cc-{kind.lower()} {ver}",
        )
    },
    "cc0": "CC0-1.0", "cc0 1.0": "CC0-1.0", "cc-0": "CC0-1.0", "cc-0-1.0": "CC0-1.0",
    "cc-pd": "CC-PDDC", "cc pd": "CC-PDDC", "cc pddc": "CC-PDDC",
    "cc public domain": "CC-PDDC", "publicdomain": "CC-PDDC",
    "cc-pdm": "CC-PDM-1.0", "cc pdm 1.0": "CC-PDM-1.0", "pdm-1.0": "CC-PDM-1.0",
    "apache 2.0": "Apache-2.0", "apache-2": "Apache-2.0", "apache license 2.0": "Apache-2.0",
    "mit license": "MIT",
    "pd": "LicenseRef-PublicDomain", "public-domain": "LicenseRef-PublicDomain",
    "public domain": "LicenseRef-PublicDomain",
    "arxiv-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv 1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv-nonexclusive-distrib-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "nonexclusive-distrib-1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv nonexclusive-distrib 1.0": "LicenseRef-arXiv-nonexclusive-distrib-1.0",
    "arxiv-assumed-1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "assumed-1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "arxiv assumed 1991-2003": "LicenseRef-arXiv-assumed-1991-2003",
    "arr": "LicenseRef-AllRightsReserved",
    "all-rights-reserved": "LicenseRef-AllRightsReserved",
    "all rights reserved": "LicenseRef-AllRightsReserved",
    "proprietary": "LicenseRef-AllRightsReserved",
    "unknown-unverified": "LicenseRef-AllRightsReserved",
}


def _normalize_url_host_path(raw: str) -> str:
  if not (cleaned := raw.strip()):
    return ""
  parsed = urllib.parse.urlparse(cleaned)
  if parsed.scheme in ("http", "https") and parsed.netloc:
    host, path = parsed.netloc.lower(), parsed.path
  else:
    host, _, path = re.sub(r"^https?://", "", cleaned, flags=re.IGNORECASE).partition("/")
    host = host.lower()
  host = host.removeprefix("www.")
  norm_path = re.sub(r"/{2,}", "/", path.strip("/")).lower()
  if host == "creativecommons.org":
    norm_path = re.sub(r"/(?:legalcode|deed)(?:\.[a-z0-9_-]+)?$", "", norm_path)
  elif host == "spdx.org":
    norm_path = norm_path.removesuffix(".html")
  return f"{host}/{norm_path}" if norm_path else host


_LICENSE_URL_PATH_MAP: dict[str, str] = {
    **{_normalize_url_host_path(url): spdx for spdx, url in CANONICAL_LICENSE_URLS.items()},
    "opensource.org/license/bsd-2-clause": "BSD-2-Clause",
    "opensource.org/license/bsd-3-clause": "BSD-3-Clause",
    "opensource.org/licenses/0bsd": "0BSD",
    "creativecommons.org/publicdomain/certification/1.0": "CC-PDDC",
    "creativecommons.org/publicdomain/certification": "CC-PDDC",
    "apache.org/licenses/license-2.0.html": "Apache-2.0",
    "apache.org/licenses/license-2.0.txt": "Apache-2.0",
    "opensource.org/licenses/apache-2.0": "Apache-2.0",
    "opensource.org/license/apache-2-0": "Apache-2.0",
    "opensource.org/license/mit": "MIT",
    "mit-license.org": "MIT",
}


def _match_single_license_token(raw: str) -> str | None:
  if not (cleaned := _collapse_ws(raw)):
    return None
  if hit := _LICENSE_ALIAS_MAP.get(cleaned.lower()):
    return hit
  hp = _normalize_url_host_path(cleaned)
  if hit := _LICENSE_URL_PATH_MAP.get(hp):
    return hit
  if hp.startswith("spdx.org/licenses/"):
    return _LICENSE_CANONICAL_LOWER.get(hp.removeprefix("spdx.org/licenses/"))
  return None


def normalize_license_to_v04(
    raw_license: str = "",
    license_url: str = "",
    submitted_date: str = "",
    year: int | None = None,
) -> str:
  """Maps a license URL, SPDX ID, or legacy label to a canonical `v0.4` value."""
  lic_raw, url_raw = (raw_license or "").strip(), (license_url or "").strip()
  from_lic = _match_single_license_token(lic_raw) if lic_raw else None
  from_url = _match_single_license_token(url_raw) if url_raw else None
  if from_lic and from_url and from_lic != from_url:
    raise FormalizationYamlError(
        f"Conflicting license {lic_raw!r} ({from_lic}) and license_url {url_raw!r} ({from_url})."
    )
  if resolved := (from_lic or from_url):
    return resolved
  if not lic_raw and not url_raw:
    sd = (submitted_date or "").strip()
    if (_ISO_DATE_RE.match(sd) and "1991-01-01" <= sd < ASSUMED_PRE_2004_CUTOFF) or (
        _is_strict_int(year) and year is not None and 1991 <= year <= 2003
    ):
      return "LicenseRef-arXiv-assumed-1991-2003"
    raise FormalizationYamlError(
        "Missing source license (provide a canonical v0.4 license or license_url)."
    )
  raise FormalizationYamlError(
      f"Unrecognized or non-canonical source license: raw_license={lic_raw!r}, "
      f"license_url={url_raw!r}. Allowed values: {', '.join(CANONICAL_SOURCE_LICENSES)}."
  )


def canonical_license_url_for_v04(spdx: str, raw_license_url: str = "") -> str:
  """Returns canonical `https://` license URL for `spdx` (or `''` when none exists)."""
  if url := CANONICAL_LICENSE_URLS.get(spdx):
    return url
  cleaned = (raw_license_url or "").strip()
  return cleaned if _HTTP_URL_RE.match(cleaned) else ""


def is_allowed_source_license(spdx: str) -> bool:
  """Returns True iff `spdx` is allowed by Formal Papers intake policy."""
  return spdx in ALLOWED_INTAKE_LICENSES


def requires_cc_attribution(spdx: str) -> bool:
  """Returns True iff `spdx` is a Creative Commons `CC-BY*` license."""
  return spdx in CC_ATTRIBUTION_LICENSES


def requires_cc_share_alike(spdx: str) -> bool:
  """Returns True iff `spdx` carries a Creative Commons ShareAlike obligation."""
  return spdx in CC_SHARE_ALIKE_LICENSES


def is_non_commercial_license(spdx: str) -> bool:
  """Returns True iff `spdx` carries a NonCommercial (`CC-BY-NC*`) restriction."""
  return spdx in CC_NON_COMMERCIAL_LICENSES


def validate_public_domain_source_entry(
    src: Mapping[str, Any],
    *,
    field_prefix: str = "$.sources[0]",
    slug: str = "",
    index: int = 0,
) -> list[str]:
  """Validates `LicenseRef-PublicDomain`: non-arXiv source with integer `year <= 1930`."""
  if src.get("license") != "LicenseRef-PublicDomain":
    return []
  out: list[str] = []
  is_arxiv = (
      str(src.get("source_category") or "").strip().lower() == "arxiv"
      or "arxiv" in src
      or "arxiv_version" in src
      or str(src.get("id") or "").strip().lower().startswith("arxiv:")
      or "arxiv.org/" in str(src.get("url") or "").strip().lower()
      or (index == 0 and slug.strip().lower().startswith("arxiv-"))
  )
  if is_arxiv:
    out.append(
        f"{field_prefix}.license: `LicenseRef-PublicDomain` is invalid for arXiv "
        "sources (requires `source_category != 'arxiv'` and no `arxiv` field; "
        "use `CC0-1.0` for arXiv publicdomain/zero/1.0 works)."
    )
  yr = src.get("year")
  if (
      "year" not in src
      or not _is_strict_int(yr)
      or yr == 0
      or yr < MIN_SOURCE_YEAR
      or yr > PRE_1931_PUBLIC_DOMAIN_MAX_YEAR
  ):
    out.append(
        f"{field_prefix}.license: `LicenseRef-PublicDomain` requires an explicit "
        f"non-zero pre-1931 integer `year <= {PRE_1931_PUBLIC_DOMAIN_MAX_YEAR}`, got {yr!r}."
    )
  return out


# ---------------------------------------------------------------------------
# TeX accent decoding & author array parser
# ---------------------------------------------------------------------------

_TEX_COMBINING_ACCENTS: dict[str, str] = {
    "'": "\u0301", "`": "\u0300", "^": "\u0302", '"': "\u0308", "~": "\u0303",
    "=": "\u0304", ".": "\u0307", "u": "\u0306", "v": "\u030c", "H": "\u030b",
    "c": "\u0327", "k": "\u0328", "r": "\u030a", "d": "\u0323", "b": "\u0331",
}
_TEX_NAMED_SYMBOLS: dict[str, str] = {
    "l": "ł", "L": "Ł", "o": "ø", "O": "Ø", "aa": "å", "AA": "Å",
    "ae": "æ", "AE": "Æ", "oe": "œ", "OE": "Œ", "ss": "ß", "SS": "ẞ",
    "dj": "đ", "DJ": "Đ", "dh": "ð", "DH": "Ð", "ng": "ŋ", "NG": "Ŋ",
    "th": "þ", "TH": "Þ", "i": "ı", "j": "ȷ",
}
_TEX_ACCENT_PATTERNS: tuple[re.Pattern[str], ...] = tuple(
    re.compile(p)
    for p in (
        r"\{\\(['`^\"~=.]|[uvHckrdb])\s*\{\s*\\?([A-Za-z])\s*\}\}",
        r"\{\\(['`^\"~=.])\\?([A-Za-z])\}",
        r"\{\\([uvHckrdb])\s+\\?([A-Za-z])\}",
        r"\\(['`^\"~=.]|[uvHckrdb])\s*\{\s*\\?([A-Za-z])\s*\}",
        r"\\(['`^\"~=.])\\?([A-Za-z])",
        r"\\([uvHckrdb])\s+\\?([A-Za-z])",
    )
)
_TEX_SYM_ALT = "aa|AA|ae|AE|oe|OE|ss|SS|dj|DJ|dh|DH|ng|NG|th|TH|[lLoOij]"
_TEX_BRACED_SYM_RE = re.compile(rf"\{{\\({_TEX_SYM_ALT})\s*\}}")
_TEX_EMPTY_ARG_SYM_RE = re.compile(rf"\\({_TEX_SYM_ALT})(?:\{{\}}|(?=\s|[^A-Za-z]))")


def _replace_tex_accent(m: re.Match[str]) -> str:
  raw, cmd, ch = m.group(0), m.group(1), m.group(2)
  if f"\\{ch}" in raw and ch not in ("i", "j"):
    return raw
  return unicodedata.normalize("NFC", ch + _TEX_COMBINING_ACCENTS[cmd])


def decode_tex_accents(text: str, *, strip_protective_braces: bool = True) -> str:
  """Decodes LaTeX diacritic/letter macros into clean NFC UTF-8."""
  if not text:
    return ""
  s = text
  for pat in _TEX_ACCENT_PATTERNS:
    s = pat.sub(_replace_tex_accent, s)
  s = _TEX_BRACED_SYM_RE.sub(lambda m: _TEX_NAMED_SYMBOLS[m.group(1)], s)
  if "$" not in s:
    s = _TEX_EMPTY_ARG_SYM_RE.sub(lambda m: _TEX_NAMED_SYMBOLS[m.group(1)], s)
    s = s.replace("\\&", "&")
    if strip_protective_braces:
      s = re.sub(r"\{([^{}\\]+)\}", r"\1", s)
    if "http" not in s:
      s = s.replace("~", " ")
  return unicodedata.normalize("NFC", _collapse_ws(s))


_ATOM_AUTHOR_NAME_RE = re.compile(
    r"<(?:[a-zA-Z0-9_]+:)?author\b[^>]*>[\s\S]*?"
    r"<(?:[a-zA-Z0-9_]+:)?name\b[^>]*>([\s\S]*?)</(?:[a-zA-Z0-9_]+:)?name>"
    r"[\s\S]*?</(?:[a-zA-Z0-9_]+:)?author>",
    re.IGNORECASE,
)
_NAME_SUFFIX_RE = re.compile(
    r"^(?:Jr\.?|Sr\.?|II|III|IV|V|Ph\.?D\.?|M\.?D\.?|FRS)$", re.IGNORECASE
)
_COLLAB_COLON_RE = re.compile(
    r"^[^:]{2,80}\b(?:collaboration|consortium|group|team)\s*:\s*(.+)$", re.IGNORECASE
)


def _split_top_level(text: str, sep: str) -> list[str]:
  """Splits `text` on `sep` only outside balanced `(...)` and `{...}`."""
  out: list[str] = []
  paren = brace = start = i = 0
  n, m = len(text), len(sep)
  while i < n:
    ch = text[i]
    if ch == "(":
      paren += 1
    elif ch == ")" and paren:
      paren -= 1
    elif ch == "{":
      brace += 1
    elif ch == "}" and brace:
      brace -= 1
    elif not paren and not brace and text.startswith(sep, i):
      out.append(text[start:i])
      i += m
      start = i
      continue
    i += 1
  out.append(text[start:])
  return out


def _normalize_double_comma_suffix(name: str) -> str:
  if name.count(",") == 2:
    p0, p1, p2 = (p.strip() for p in name.split(","))
    if p0 and p1 and p2 and _NAME_SUFFIX_RE.match(p1):
      return f"{p2} {p0}, {p1}"
  return name


def _clean_single_author_name(raw: str) -> str:
  s = re.sub(r"\\thanks\{[^{}]*\}|\\footnotemark(?:\[[^\]]*\])?|\$\s*\^\{?[^{}$]*\}?\s*\$", "", raw.strip())
  while (m := re.search(r"\s*\([^()]*\)\s*$", s)) and (prefix := s[: m.start()].strip()):
    s = prefix
  s = _normalize_double_comma_suffix(decode_tex_accents(s, strip_protective_braces=True))
  if s.count(",") == 1:
    left, right = (p.strip() for p in s.split(",", 1))
    if left and right and not _NAME_SUFFIX_RE.match(right):
      s = f"{right} {left}"
  s = re.sub(r"^(?:and|&)\s+|\s+(?:and|&)$", "", s, flags=re.IGNORECASE)
  return _collapse_ws(s).strip(";, ")


def split_authors_to_list(raw_authors: str | Sequence[str]) -> list[str]:
  """Parses sequence, Atom XML, BibTeX, LaTeX `\\and`, or comma author lists."""
  if isinstance(raw_authors, (list, tuple)):
    out: list[str] = []
    for item in raw_authors:
      if not isinstance(item, str):
        raise FormalizationYamlError(f"Author entry must be a string, got {type(item).__name__}.")
      if c := _normalize_double_comma_suffix(decode_tex_accents(item, strip_protective_braces=True)):
        out.append(c)
    return out
  if not isinstance(raw_authors, str):
    raise FormalizationYamlError(f"Unsupported authors input type: {type(raw_authors).__name__}.")
  if not (text := raw_authors.strip()):
    return []

  if atom_hits := _ATOM_AUTHOR_NAME_RE.findall(text):
    return [
        nm
        for h in atom_hits
        if (nm := _clean_single_author_name(html.unescape(re.sub(r"<[^>]+>", "", h))))
    ]

  if (m_col := _COLLAB_COLON_RE.match(text)) and m_col.group(1).strip():
    text = m_col.group(1).strip()
  text = _collapse_ws(re.sub(r"\\and\b", " and ", text))

  if len(semi := [p.strip() for p in _split_top_level(text, ";") if p.strip()]) >= 2:
    return [c for p in semi if (c := _clean_single_author_name(p))]

  and_parts = [p.strip() for p in _split_top_level(text, " and ") if p.strip()]
  if len(and_parts) >= 2 and not any(p.endswith(",") for p in and_parts[:-1]):
    splits = [_split_top_level(p, ",") for p in and_parts]
    looks_bibtex = all(
        len(cs) <= 2 or (len(cs) == 3 and bool(_NAME_SUFFIX_RE.match(cs[1].strip())))
        for cs in splits
    )
    if (
        looks_bibtex
        and len(splits[0]) == 2
        and "," not in and_parts[-1]
        and len(splits[0][0].split()) >= 2
        and len(splits[0][1].split()) >= 2
        and not _NAME_SUFFIX_RE.match(splits[0][1].strip())
    ):
      looks_bibtex = False
    if looks_bibtex:
      return [c for p in and_parts if (c := _clean_single_author_name(p))]

  chunks: list[str] = []
  for raw_seg in _split_top_level(text, ","):
    if not (seg := raw_seg.strip()):
      continue
    for idx, sa in enumerate(s.strip() for s in _split_top_level(seg, " and ") if s.strip()):
      if idx == 0 and chunks and _NAME_SUFFIX_RE.match(sa):
        chunks[-1] = f"{chunks[-1]}, {sa}"
      else:
        chunks.append(sa)
  return [
      c
      for chunk in chunks
      if (c := _clean_single_author_name(chunk))
      and not re.match(r"^et\.?\s+al\.?$", c, re.IGNORECASE)
  ]


# ---------------------------------------------------------------------------
# Stdlib YAML 1.2 subset parser & canonical deterministic YAML emitter
# ---------------------------------------------------------------------------

_YAML_SIMPLE_ESCAPES: dict[str, str] = {
    "0": "\x00", "a": "\x07", "b": "\x08", "t": "\t", "\t": "\t", "n": "\n",
    "v": "\x0b", "f": "\x0c", "r": "\r", "e": "\x1b", " ": " ", '"': '"',
    "/": "/", "\\": "\\", "N": "\x85", "_": "\xa0", "L": "\u2028", "P": "\u2029",
}
_YAML_HEX_ESCAPE_LEN: dict[str, int] = {"x": 2, "u": 4, "U": 8}
_YAML_INT_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)$")
_YAML_FLOAT_RE = re.compile(
    r"^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+(?:[eE][+-]?[0-9]+)?|[eE][+-]?[0-9]+)$"
)
_YAML_SAFE_KEY_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")
_YAML_RESERVED_KEYS: frozenset[str] = frozenset({"true", "false", "null", "yes", "no", "on", "off"})
_YAML_OUT_ESCAPES: dict[str, str] = {
    "\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t",
}


def _fold_flow_newlines(s: str, i: int, out: list[str]) -> int:
  while out and out[-1] in (" ", "\t"):
    out.pop()
  n, nl_count = len(s), 0
  while i < n and s[i] == "\n":
    nl_count += 1
    i += 1
    while i < n and s[i] in (" ", "\t"):
      i += 1
  out.append(" " if nl_count == 1 else "\n" * (nl_count - 1))
  return i


def _decode_double_quoted_yaml(s: str, start: int, lineno: int) -> tuple[str, int]:
  i, n, out = start + 1, len(s), []
  while i < n:
    ch = s[i]
    if ch == '"':
      return "".join(out), i + 1
    if ch == "\\":
      if i + 1 >= n:
        raise FormalizationYamlError(f"Line {lineno}: unterminated escape in double-quoted string.")
      esc = s[i + 1]
      i += 2
      if esc == "\n":
        while i < n and s[i] in (" ", "\t"):
          i += 1
      elif esc in _YAML_SIMPLE_ESCAPES:
        out.append(_YAML_SIMPLE_ESCAPES[esc])
      elif hlen := _YAML_HEX_ESCAPE_LEN.get(esc):
        hex_str = s[i : i + hlen]
        if len(hex_str) != hlen or not re.fullmatch(r"[0-9A-Fa-f]+", hex_str):
          raise FormalizationYamlError(f"Line {lineno}: invalid \\{esc} escape \\{esc}{hex_str!r}.")
        cp = int(hex_str, 16)
        if cp > 0x10FFFF or 0xD800 <= cp <= 0xDFFF:
          raise FormalizationYamlError(f"Line {lineno}: invalid Unicode code point U+{cp:X}.")
        out.append(chr(cp))
        i += hlen
      else:
        raise FormalizationYamlError(f"Line {lineno}: unknown YAML escape sequence \\{esc!r}.")
    elif ch == "\n":
      i = _fold_flow_newlines(s, i, out)
    else:
      out.append(ch)
      i += 1
  raise FormalizationYamlError(f"Line {lineno}: unterminated double-quoted string.")


def _decode_single_quoted_yaml(s: str, start: int, lineno: int) -> tuple[str, int]:
  i, n, out = start + 1, len(s), []
  while i < n:
    ch = s[i]
    if ch == "'":
      if i + 1 < n and s[i + 1] == "'":
        out.append("'")
        i += 2
      else:
        return "".join(out), i + 1
    elif ch == "\n":
      i = _fold_flow_newlines(s, i, out)
    else:
      out.append(ch)
      i += 1
  raise FormalizationYamlError(f"Line {lineno}: unterminated single-quoted string.")


def _strip_inline_comment(s: str) -> str:
  for idx, ch in enumerate(s):
    if ch == "#" and (idx == 0 or s[idx - 1] in (" ", "\t")):
      return s[:idx].rstrip(" \t")
  return s.rstrip(" \t")


def _parse_plain_scalar(raw: str, lineno: int) -> Any:
  if not (val := _strip_inline_comment(raw).strip()):
    return None
  if val[0] in ("&", "*", "!"):
    raise FormalizationYamlError(
        f"Line {lineno}: YAML anchors, aliases, and tags are forbidden ({val!r})."
    )
  if val in ("null", "Null", "NULL", "~"):
    return None
  if val in ("true", "True", "TRUE"):
    return True
  if val in ("false", "False", "FALSE"):
    return False
  if _YAML_INT_RE.match(val):
    return int(val)
  if _YAML_FLOAT_RE.match(val):
    return float(val)
  return val


def _skip_flow_ws(s: str, i: int) -> int:
  n = len(s)
  while i < n:
    if s[i] in (" ", "\t", "\n"):
      i += 1
    elif s[i] == "#":
      nl = s.find("\n", i)
      i = n if nl == -1 else nl + 1
    else:
      break
  return i


def _parse_flow_node(s: str, i: int, lineno: int) -> tuple[Any, int]:
  """Parses a YAML flow value (`[...]`, `{...}`, quoted, or plain scalar)."""
  i, n = _skip_flow_ws(s, i), len(s)
  if i >= n:
    raise FormalizationYamlError(f"Line {lineno}: unexpected end of flow value.")
  ch = s[i]
  if ch in ('"', "'"):
    dec = _decode_double_quoted_yaml if ch == '"' else _decode_single_quoted_yaml
    return dec(s, i, lineno)
  if ch == "[":
    items: list[Any] = []
    i = _skip_flow_ws(s, i + 1)
    while i < n and s[i] != "]":
      val, i = _parse_flow_node(s, i, lineno)
      items.append(val)
      i = _skip_flow_ws(s, i)
      if i < n and s[i] == ",":
        i = _skip_flow_ws(s, i + 1)
      elif i >= n or s[i] != "]":
        raise FormalizationYamlError(f"Line {lineno}: expected ',' or ']' in flow sequence.")
    if i >= n:
      raise FormalizationYamlError(f"Line {lineno}: unterminated flow sequence '['.")
    return items, i + 1
  if ch == "{":
    mapping: dict[str, Any] = {}
    i = _skip_flow_ws(s, i + 1)
    while i < n and s[i] != "}":
      if s[i] in ('"', "'"):
        dec = _decode_double_quoted_yaml if s[i] == '"' else _decode_single_quoted_yaml
        key, i = dec(s, i, lineno)
      else:
        k0 = i
        while i < n and s[i] not in (":", ",", "}", "\n", "#"):
          i += 1
        if not (key := s[k0:i].strip()):
          raise FormalizationYamlError(f"Line {lineno}: empty key in flow mapping.")
      i = _skip_flow_ws(s, i)
      if i >= n or s[i] != ":":
        raise FormalizationYamlError(f"Line {lineno}: expected ':' after key {key!r}.")
      if key in mapping:
        raise FormalizationYamlError(f"Line {lineno}: duplicate mapping key {key!r}.")
      mapping[key], i = _parse_flow_node(s, i + 1, lineno)
      i = _skip_flow_ws(s, i)
      if i < n and s[i] == ",":
        i = _skip_flow_ws(s, i + 1)
      elif i >= n or s[i] != "}":
        raise FormalizationYamlError(f"Line {lineno}: expected ',' or '}}' in flow mapping.")
    if i >= n:
      raise FormalizationYamlError(f"Line {lineno}: unterminated flow mapping '{{'.")
    return mapping, i + 1

  start = i
  while i < n:
    c = s[i]
    if (
        c in (",", "]", "}")
        or (c == ":" and (i + 1 >= n or s[i + 1] in (" ", "\t", "\n", ",", "]", "}")))
        or (c == "#" and i > start and s[i - 1] in (" ", "\t"))
    ):
      break
    i += 1
  if not (raw_tok := re.sub(r"\s*\n\s*", " ", s[start:i]).strip()):
    raise FormalizationYamlError(f"Line {lineno}: empty flow element.")
  return _parse_plain_scalar(raw_tok, lineno), i


def _is_seq_entry(s: str) -> bool:
  return s == "-" or s.startswith(("- ", "-\t"))


def _is_doc_marker(line: str, marker: str = "") -> bool:
  markers = (marker,) if marker else ("---", "...")
  return any(line == m or line.startswith((f"{m} ", f"{m}\t")) for m in markers)


def _split_mapping_kv(content: str, lineno: int) -> tuple[str, str] | None:
  if not content:
    return None
  if content[0] in ('"', "'"):
    dec = _decode_double_quoted_yaml if content[0] == '"' else _decode_single_quoted_yaml
    key, end = dec(content, 0, lineno)
    rest = content[end:].lstrip(" \t")
    return (key, rest[1:].lstrip(" \t")) if rest == ":" or rest.startswith((": ", ":\t")) else None
  depth = 0
  for idx, ch in enumerate(content):
    if ch in ("[", "{"):
      depth += 1
    elif ch in ("]", "}") and depth:
      depth -= 1
    elif not depth and ch == "#" and idx > 0 and content[idx - 1] in (" ", "\t"):
      return None
    elif not depth and ch == ":" and (idx + 1 == len(content) or content[idx + 1] in (" ", "\t")):
      if not (key := content[:idx].rstrip(" \t")):
        raise FormalizationYamlError(f"Line {lineno}: empty mapping key.")
      return key, content[idx + 1 :].lstrip(" \t")
  return None


def _fold_block_lines(lines: list[str]) -> str:
  out: list[str] = []
  for idx, ln in enumerate(lines):
    out.append(ln)
    if idx + 1 < len(lines):
      nxt = lines[idx + 1]
      if ln == "" or ln.startswith((" ", "\t")) or nxt.startswith((" ", "\t")):
        out.append("\n")
      elif nxt != "":
        out.append(" ")
  return "".join(out)


class _StdlibYamlParser:
  """Indentation-aware YAML 1.2 block/flow parser for `formalization.yaml`."""

  def __init__(self, text: str) -> None:
    self.lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    self.n = len(self.lines)
    self.idx = 0

  def _indent(self, line: str, lineno: int) -> int:
    stripped = line.lstrip(" ")
    if stripped.startswith("\t"):
      raise FormalizationYamlError(f"Line {lineno}: tab indentation is invalid in YAML.")
    return len(line) - len(stripped)

  def _skip_ignorable(self) -> None:
    while self.idx < self.n:
      ln = self.lines[self.idx]
      s = ln.lstrip(" \t")
      if not s or s.startswith("#"):
        self.idx += 1
        continue
      if "\t" in ln[: len(ln) - len(s)]:
        raise FormalizationYamlError(f"Line {self.idx + 1}: tab indentation is invalid in YAML.")
      break

  def parse(self) -> Any:
    self._skip_ignorable()
    if self.idx < self.n and _is_doc_marker(self.lines[self.idx], "---"):
      if _strip_inline_comment(self.lines[self.idx][3:]).strip():
        raise FormalizationYamlError(f"Line {self.idx + 1}: unexpected value on `---` line.")
      self.idx += 1
      self._skip_ignorable()
    if self.idx >= self.n or _is_doc_marker(self.lines[self.idx], "..."):
      self.idx += int(self.idx < self.n)
      self._ensure_eof()
      return None
    result = self._parse_node(self._indent(self.lines[self.idx], self.idx + 1))
    self._ensure_eof()
    return result

  def _ensure_eof(self) -> None:
    self._skip_ignorable()
    if self.idx < self.n and _is_doc_marker(self.lines[self.idx], "..."):
      self.idx += 1
      self._skip_ignorable()
    if self.idx < self.n:
      ln = self.lines[self.idx]
      msg = (
          "multi-document YAML streams are not allowed."
          if _is_doc_marker(ln, "---")
          else f"unexpected trailing content: {ln!r}."
      )
      raise FormalizationYamlError(f"Line {self.idx + 1}: {msg}")

  def _parse_block_scalar(self, header: str, parent_indent: int, lineno: int) -> str:
    style, chomp, block_indent = header[0], "clip", None
    for ch in _strip_inline_comment(header[1:]).strip():
      if ch in ("-", "+") and chomp == "clip":
        chomp = "strip" if ch == "-" else "keep"
      elif ch.isdigit() and ch != "0" and block_indent is None:
        block_indent = parent_indent + int(ch)
      else:
        raise FormalizationYamlError(f"Line {lineno}: invalid block scalar header {header!r}.")

    collected: list[tuple[int, str]] = []
    max_blank = 0
    while self.idx < self.n and not _is_doc_marker(ln := self.lines[self.idx]):
      spaces = len(ln) - len(ln.lstrip(" "))
      if spaces == len(ln):
        max_blank = max(max_blank, spaces if block_indent is None else 0)
        collected.append((spaces, ""))
        self.idx += 1
        continue
      if spaces <= parent_indent or (block_indent is not None and spaces < block_indent):
        break
      if block_indent is None:
        if max_blank > spaces:
          raise FormalizationYamlError(
              f"Line {self.idx + 1}: over-indented empty line before block scalar."
          )
        block_indent = spaces
      collected.append((spaces, ln[block_indent:]))
      self.idx += 1

    if block_indent is None:
      return "\n" * len(collected) if chomp == "keep" else ""
    end = len(collected)
    while end and not collected[end - 1][1] and collected[end - 1][0] <= block_indent:
      end -= 1
    body = [txt or " " * max(0, sp - block_indent) for sp, txt in collected[:end]]
    if not body:
      return "\n" * (len(collected) - end) if chomp == "keep" else ""
    core = "\n".join(body) if style == "|" else _fold_block_lines(body)
    if chomp == "strip":
      return core
    return core + "\n" * (1 + (len(collected) - end if chomp == "keep" else 0))

  def _parse_inline(self, tail: str, *, parent_indent: int, lineno: int) -> Any:
    if tail.startswith(("|", ">")):
      return self._parse_block_scalar(tail, parent_indent, lineno)
    if tail.startswith(('"', "'", "[", "{")):
      joined = "\n".join([tail, *self.lines[lineno:]])
      val, pos = _parse_flow_node(joined, 0, lineno)
      consumed = joined[:pos].count("\n")
      nl = joined.find("\n", pos)
      if rem := _strip_inline_comment(joined[pos:] if nl == -1 else joined[pos:nl]).strip():
        raise FormalizationYamlError(
            f"Line {lineno + consumed}: unexpected trailing tokens {rem!r} after flow value."
        )
      self.idx = lineno + consumed
      return val

    first = _strip_inline_comment(tail).strip()
    parts = [first]
    if first == tail.strip():
      while self.idx < self.n:
        nxt = self.lines[self.idx]
        s = nxt.lstrip(" ")
        if not s or s.startswith("#") or _is_doc_marker(nxt):
          break
        ind = self._indent(nxt, self.idx + 1)
        cont = nxt[ind:]
        if ind <= parent_indent or _is_seq_entry(cont) or _split_mapping_kv(cont, self.idx + 1):
          break
        seg = _strip_inline_comment(cont).strip()
        parts.append(seg)
        self.idx += 1
        if seg != cont.strip():
          break
    return _parse_plain_scalar(parts[0], lineno) if len(parts) == 1 else " ".join(parts)

  def _parse_node(self, indent: int) -> Any:
    content, lineno = self.lines[self.idx][indent:], self.idx + 1
    if _is_seq_entry(content):
      return self._parse_sequence(indent)
    if _split_mapping_kv(content, lineno) is not None:
      return self._parse_mapping(indent)
    self.idx += 1
    return self._parse_inline(content, parent_indent=indent - 1, lineno=lineno)

  def _parse_sequence(self, seq_indent: int) -> list[Any]:
    items: list[Any] = []
    while self.idx < self.n:
      self._skip_ignorable()
      if self.idx >= self.n or _is_doc_marker(ln := self.lines[self.idx]):
        break
      lineno = self.idx + 1
      ind = self._indent(ln, lineno)
      if ind < seq_indent:
        break
      if ind > seq_indent:
        raise FormalizationYamlError(
            f"Line {lineno}: unexpected indentation {ind} in sequence (expected {seq_indent})."
        )
      if not _is_seq_entry(content := ln[ind:]):
        break
      raw_after = content[1:]
      if (after := raw_after.lstrip(" ")).startswith("\t"):
        raise FormalizationYamlError(f"Line {lineno}: tab indentation after '-' is invalid in YAML.")
      self.idx += 1
      if not after or after.startswith("#"):
        self._skip_ignorable()
        nxt_ind = (
            self._indent(self.lines[self.idx], self.idx + 1)
            if self.idx < self.n and not _is_doc_marker(self.lines[self.idx])
            else -1
        )
        items.append(self._parse_node(nxt_ind) if nxt_ind > seq_indent else None)
      elif kv := _split_mapping_kv(after, lineno):
        item_indent = seq_indent + 1 + len(raw_after) - len(after)
        first_val = self._parse_map_value(kv[1], map_indent=item_indent, lineno=lineno)
        items.append(self._parse_mapping(item_indent, {kv[0]: first_val}))
      else:
        items.append(self._parse_inline(after, parent_indent=seq_indent, lineno=lineno))
    return items

  def _parse_map_value(self, val_tail: str, *, map_indent: int, lineno: int) -> Any:
    s = val_tail.lstrip(" ")
    if s and not s.startswith("#"):
      return self._parse_inline(s, parent_indent=map_indent, lineno=lineno)
    self._skip_ignorable()
    if self.idx >= self.n or _is_doc_marker(nxt := self.lines[self.idx]):
      return None
    nxt_ind = self._indent(nxt, self.idx + 1)
    if nxt_ind > map_indent:
      return self._parse_node(nxt_ind)
    if nxt_ind == map_indent and _is_seq_entry(nxt[nxt_ind:]):
      return self._parse_sequence(nxt_ind)
    return None

  def _parse_mapping(
      self, map_indent: int, initial: dict[str, Any] | None = None
  ) -> dict[str, Any]:
    result = {} if initial is None else initial
    while self.idx < self.n:
      self._skip_ignorable()
      if self.idx >= self.n or _is_doc_marker(ln := self.lines[self.idx]):
        break
      lineno = self.idx + 1
      ind = self._indent(ln, lineno)
      if ind < map_indent:
        break
      if ind > map_indent:
        raise FormalizationYamlError(
            f"Line {lineno}: unexpected indentation {ind} in mapping (expected {map_indent})."
        )
      content = ln[ind:]
      if _is_seq_entry(content):
        break
      kv = _split_mapping_kv(content, lineno)
      if kv is None:
        raise FormalizationYamlError(
            f"Line {lineno}: expected `key: value` mapping entry, got {content!r}."
        )
      key, val_tail = kv
      if key in result:
        raise FormalizationYamlError(f"Line {lineno}: duplicate YAML mapping key {key!r}.")
      self.idx += 1
      result[key] = self._parse_map_value(val_tail, map_indent=map_indent, lineno=lineno)
    return result


def parse_yaml_stdlib(text: str) -> Any:
  """Parses a single YAML 1.2 document using the stdlib-only parser."""
  if not isinstance(text, str):
    raise FormalizationYamlError("YAML input must be a UTF-8 string.")
  return _StdlibYamlParser(text).parse()


def _decode_strict_utf8(raw: str | bytes) -> str:
  if isinstance(raw, bytes):
    if b"\x00" in raw:
      raise FormalizationYamlError("NUL byte (\\x00) forbidden in formalization.yaml.")
    if raw.startswith(b"\xef\xbb\xbf"):
      raise FormalizationYamlError(
          "UTF-8 BOM (EF BB BF) forbidden in formalization.yaml; use plain UTF-8."
      )
    try:
      text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
      raise FormalizationYamlError(
          f"Invalid UTF-8 encoding in formalization.yaml: {exc}"
      ) from exc
  elif isinstance(raw, str):
    if raw.startswith("\ufeff"):
      raise FormalizationYamlError(
          "UTF-8 BOM (U+FEFF) forbidden in formalization.yaml; use plain UTF-8."
      )
    text = raw
  else:
    raise FormalizationYamlError(f"Expected str or bytes, got {type(raw).__name__}.")
  if "\ufffd" in text:
    raise FormalizationYamlError("U+FFFD replacement character forbidden in formalization.yaml.")
  if m := _FORBIDDEN_CTRL_RE.search(text):
    raise FormalizationYamlError(
        f"Forbidden control character U+{ord(m.group(0)):04X} in formalization.yaml."
    )
  return text


def load_formalization_yaml(raw: str | bytes) -> dict[str, Any]:
  """Decodes and parses a `formalization.yaml` document into a `dict`."""
  parsed = parse_yaml_stdlib(_decode_strict_utf8(raw))
  if not isinstance(parsed, dict):
    raise FormalizationYamlError(
        f"Top-level formalization.yaml value must be a YAML mapping, got {type(parsed).__name__}."
    )
  return parsed


def load_formalization_yaml_file(path: Path) -> dict[str, Any]:
  """Reads and parses `path` as a strict UTF-8 `formalization.yaml` mapping."""
  return load_formalization_yaml(path.read_bytes())


def _quote_yaml_str(value: str) -> str:
  parts = ['"']
  for ch in value:
    if esc := _YAML_OUT_ESCAPES.get(ch):
      parts.append(esc)
    elif (c := ord(ch)) < 0x20 or 0x7F <= c <= 0x9F or c in (0x2028, 0x2029, 0xFEFF):
      parts.append(f"\\x{c:02x}" if c <= 0xFF else f"\\u{c:04x}")
    else:
      parts.append(ch)
  parts.append('"')
  return "".join(parts)


def _format_yaml_key(key: str) -> str:
  if _YAML_SAFE_KEY_RE.match(key) and key.lower() not in _YAML_RESERVED_KEYS:
    return key
  return _quote_yaml_str(key)


def _ordered_keys(mapping: Mapping[str, Any], preferred: Sequence[str]) -> list[str]:
  pref_set = set(preferred)
  return [k for k in preferred if k in mapping] + sorted(k for k in mapping if k not in pref_set)


def _format_yaml_scalar(value: Any) -> str:
  if value is None:
    return "null"
  if isinstance(value, bool):
    return "true" if value else "false"
  if isinstance(value, int):
    return str(value)
  if isinstance(value, float):
    if value != value or value in (float("inf"), float("-inf")):
      raise FormalizationYamlError(f"Non-finite float {value!r} not supported.")
    return repr(value)
  if isinstance(value, str):
    return _quote_yaml_str(value)
  raise FormalizationYamlError(f"Unsupported YAML value type {type(value).__name__}.")


def _emit_kv(
    prefix: str, key: Any, val: Any, child_indent: int, path: tuple[str, ...], out: list[str]
) -> None:
  if not isinstance(key, str):
    raise FormalizationYamlError(f"YAML mapping keys must be strings, got {type(key).__name__}.")
  fk = _format_yaml_key(key)
  if isinstance(val, Mapping):
    out.append(f"{prefix}{fk}:" + ("" if val else " {}"))
    if val:
      _emit_yaml(val, child_indent, path, out)
  elif isinstance(val, (list, tuple)):
    out.append(f"{prefix}{fk}:" + ("" if val else " []"))
    if val:
      _emit_yaml(list(val), child_indent, path, out)
  else:
    out.append(f"{prefix}{fk}: {_format_yaml_scalar(val)}")


def _emit_yaml(node: Any, indent: int, path: tuple[str, ...], out: list[str]) -> None:
  pad = " " * indent
  if isinstance(node, Mapping):
    if not (keys := _ordered_keys(node, _PATH_KEY_ORDERS.get(path, ()))) :
      out.append(f"{pad}{{}}")
      return
    for idx, k in enumerate(keys):
      if not path and idx:
        out.append("")
      _emit_kv(pad, k, node[k], indent + 2, (*path, k), out)
  elif isinstance(node, (list, tuple)):
    if not node:
      out.append(f"{pad}[]")
      return
    item_path = (*path, "[]")
    for item in node:
      if isinstance(item, Mapping):
        if not (keys := _ordered_keys(item, _PATH_KEY_ORDERS.get(item_path, ()))) :
          out.append(f"{pad}- {{}}")
        for idx, k in enumerate(keys):
          _emit_kv(f"{pad}{'- ' if idx == 0 else '  '}", k, item[k], indent + 4, (*item_path, k), out)
      elif isinstance(item, (list, tuple)):
        out.append(f"{pad}-" + ("" if item else " []"))
        if item:
          _emit_yaml(list(item), indent + 2, item_path, out)
      else:
        out.append(f"{pad}- {_format_yaml_scalar(item)}")
  else:
    out.append(f"{pad}{_format_yaml_scalar(node)}")


def dump_formalization_yaml(
    data: Mapping[str, Any],
    *,
    validate: bool = True,
    require_landed_clean: bool = False,
) -> str:
  """Serializes `data` into canonical deterministic UTF-8 `formalization.yaml`."""
  if not isinstance(data, Mapping):
    raise FormalizationYamlError("formalization.yaml root must be a mapping.")
  if validate and (
      errs := validate_formalization_yaml(data, require_landed_clean=require_landed_clean)
  ):
    raise FormalizationYamlError(
        "Refusing to emit invalid formalization.yaml:\n  - " + "\n  - ".join(errs)
    )
  lines = [f"# yaml-language-server: $schema={UPSTREAM_DISPATCHER_SCHEMA_URL}", ""]
  _emit_yaml(data, 0, (), lines)
  return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Official `v0.4.schema.json` Draft-07 validator
# ---------------------------------------------------------------------------


@functools.lru_cache(maxsize=1)
def load_official_v04_schema() -> dict[str, Any]:
  """Loads the vendored `mathlib-initiative/formalization.yaml` `v0.4` schema."""
  schema = json.loads(VENDORED_SCHEMA_PATH.read_text(encoding="utf-8"))
  if not isinstance(schema, dict):
    raise RuntimeError(f"Invalid schema JSON at {VENDORED_SCHEMA_PATH}")
  return schema


def _json_type_matches(val: Any, expected: str) -> bool:
  return (
      (expected == "object" and isinstance(val, Mapping))
      or (expected == "array" and isinstance(val, list))
      or (expected == "string" and isinstance(val, str))
      or (expected == "integer" and _is_strict_int(val))
      or (expected == "number" and _is_strict_number(val))
      or (expected == "boolean" and isinstance(val, bool))
      or (expected == "null" and val is None)
  )


def _json_equal(a: Any, b: Any) -> bool:
  if isinstance(a, bool) or isinstance(b, bool):
    return type(a) is type(b) and a == b
  return bool(a == b)


def _eval_draft7_schema(instance: Any, schema: Mapping[str, Any], path: str) -> list[str]:
  """Evaluates JSON Schema Draft-07 keywords used by `formalization.v0.4.schema.json`."""
  if "type" in schema:
    t_spec = schema["type"]
    allowed = [t_spec] if isinstance(t_spec, str) else list(t_spec)
    if not any(_json_type_matches(instance, t) for t in allowed):
      actual = "boolean" if isinstance(instance, bool) else type(instance).__name__
      return [f"{path}: expected JSON type `{'|'.join(allowed)}`, got `{actual}`."]

  errs: list[str] = []
  if "const" in schema and not _json_equal(instance, schema["const"]):
    errs.append(f"{path}: expected constant {schema['const']!r}, got {instance!r}.")
  if "enum" in schema and not any(_json_equal(instance, ev) for ev in schema["enum"]):
    errs.append(f"{path}: value {instance!r} not in allowed enum {schema['enum']!r}.")

  if isinstance(instance, str):
    if "minLength" in schema and len(instance) < int(schema["minLength"]):
      errs.append(f"{path}: string length {len(instance)} < minLength {schema['minLength']}.")
  elif _is_strict_number(instance):
    if "minimum" in schema and instance < schema["minimum"]:
      errs.append(f"{path}: value {instance} < minimum {schema['minimum']}.")
  elif isinstance(instance, list):
    if "minItems" in schema and len(instance) < int(schema["minItems"]):
      errs.append(
          f"{path}: array has {len(instance)} item(s), requires at least {schema['minItems']}."
      )
    if isinstance(item_schema := schema.get("items"), Mapping):
      for idx, elem in enumerate(instance):
        errs.extend(_eval_draft7_schema(elem, item_schema, f"{path}[{idx}]"))
  elif isinstance(instance, Mapping):
    errs.extend(f"{path}: missing required key `{k}`." for k in schema.get("required", ()) if k not in instance)
    if isinstance(props := schema.get("properties"), Mapping):
      for k, v in instance.items():
        if isinstance(sub := props.get(k), Mapping):
          errs.extend(_eval_draft7_schema(v, sub, f"{path}.{k}"))

  if isinstance(not_s := schema.get("not"), Mapping) and not _eval_draft7_schema(instance, not_s, path):
    errs.append(f"{path}: violates `not` schema constraint ({not_s}).")
  if (
      isinstance(if_s := schema.get("if"), Mapping)
      and isinstance(then_s := schema.get("then"), Mapping)
      and not _eval_draft7_schema(instance, if_s, path)
  ):
    errs.extend(_eval_draft7_schema(instance, then_s, path))
  for sub in schema.get("allOf", ()):
    if isinstance(sub, Mapping):
      errs.extend(_eval_draft7_schema(instance, sub, path))
  return errs


def validate_against_official_v04_schema(data: Any) -> list[str]:
  """Validates `data` against official `scripts/schema/formalization.v0.4.schema.json`."""
  return _eval_draft7_schema(data, load_official_v04_schema(), "$")


# ---------------------------------------------------------------------------
# Strict Formal Papers `v0.4` profile validator + `CC-BY*` README cross-check
# ---------------------------------------------------------------------------


def _is_valid_iso_date(val: str) -> bool:
  if not _ISO_DATE_RE.match(val):
    return False
  try:
    dt = datetime.date.fromisoformat(val)
  except ValueError:
    return False
  return MIN_ISO_DATE_YEAR <= dt.year <= MAX_SOURCE_YEAR


def _is_valid_http_url(val: str) -> bool:
  if not _HTTP_URL_RE.match(val):
    return False
  p = urllib.parse.urlparse(val)
  return p.scheme in ("http", "https") and "." in p.netloc and not p.netloc.startswith(".")


def _check_closed_keys(
    obj: Mapping[str, Any], allowed: Collection[str], path: str, errs: list[str]
) -> None:
  allowed_set = set(allowed)
  for k in obj:
    if not isinstance(k, str):
      errs.append(f"{path}: non-string key {k!r} is forbidden.")
    elif _is_forbidden_internal_key(k):
      errs.append(
          f"{path}.{k}: FORBIDDEN_INTERNAL_FIELD: internal field `{k}` must never "
          "appear in `formalization.yaml`."
      )
    elif k not in allowed_set:
      errs.append(
          f"{path}.{k}: UNKNOWN_FIELD: unexpected key `{k}` (allowed: {', '.join(allowed)})."
      )


_YAML_PROMPT_LEAK_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"(?i)\berrata\.md\b"), "dangling retired `ERRATA.md` reference (cite `README.md#formalization-notes`)"),
    (
        re.compile(r"(?i)(?:\brefuted[ \t]+(?:(?:&|and)[ \t]+repaired[ \t]+)?key[ \t]+results?\b|#refuted-(?:and-repaired-)?key-results?\b)"),
        "retired `Refuted Key Result(s)` phrase/anchor (fold collegially into `README.md#formalization-notes`)",
    ),
    (
        re.compile(r"(?i)\bCase[- ]?[12]\s+(?:discrepanc(?:y|ies)|source|refutation|errat(?:a|um)|disproof|repair)\b"),
        "internal workflow label (`Case-1`/`Case-2`); write standalone mathematical prose",
    ),
)


def _scan_hygiene(node: Any, path: str, errs: list[str], *, check_keys: bool = True) -> None:
  if isinstance(node, str):
    if hit := _find_mojibake(node):
      errs.append(f"{path}: MOJIBAKE_OR_BAD_ENCODING: detected {hit}.")
    for pat, msg in _YAML_PROMPT_LEAK_RULES:
      if m_lk := pat.search(node):
        errs.append(f"{path}: LEGACY_OR_INTERNAL_PROSE: {msg} (matched `{m_lk.group(0)[:60]}`).")
  elif isinstance(node, list):
    for idx, item in enumerate(node):
      _scan_hygiene(item, f"{path}[{idx}]", errs, check_keys=check_keys)
  elif isinstance(node, Mapping):
    for k, v in node.items():
      if isinstance(k, str):
        if check_keys and _is_forbidden_internal_key(k):
          errs.append(
              f"{path}.{k}: FORBIDDEN_INTERNAL_FIELD: internal field `{k}` must "
              "never appear in `formalization.yaml`."
          )
        if khit := _find_mojibake(k):
          errs.append(f"{path}.{k}: MOJIBAKE_OR_BAD_ENCODING in key: {khit}.")
      _scan_hygiene(v, f"{path}.{k}", errs, check_keys=check_keys)


def _check_str_list(val: Any, path: str, errs: list[str], *, min_items: int = 0) -> list[str]:
  if isinstance(val, str):
    errs.append(f"{path}: must be a YAML array of strings, not a single string ({val[:60]!r}).")
    return []
  if not isinstance(val, list):
    errs.append(f"{path}: must be a YAML array of strings, got `{type(val).__name__}`.")
    return []
  if len(val) < min_items:
    errs.append(f"{path}: must contain at least {min_items} item(s), got {len(val)}.")
  out: list[str] = []
  for idx, elem in enumerate(val):
    if not isinstance(elem, str):
      errs.append(f"{path}[{idx}]: must be a string, got `{type(elem).__name__}`.")
    elif not elem.strip():
      errs.append(f"{path}[{idx}]: must be a non-empty string.")
    elif elem != elem.strip():
      errs.append(f"{path}[{idx}]: must not have leading/trailing whitespace ({elem!r}).")
    else:
      out.append(elem)
  return out


STANDARD_LEAN_AXIOMS: tuple[str, ...] = ("propext", "Classical.choice", "Quot.sound")
_FORBIDDEN_STATUS_AXIOMS: frozenset[str] = frozenset({
    "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler",
})
_LEAN_AXIOM_SEG = r"(?:«[^»\r\n]+»|[^\W\d][\w'!?]*)"
_LEAN_AXIOM_IDENT_RE = re.compile(rf"^{_LEAN_AXIOM_SEG}(?:\.{_LEAN_AXIOM_SEG})+$")
_PLAIN_YAML_AXIOM_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.'!?]*$")
_AXIOMS_USED_LINE_RE = re.compile(r"^axioms-used:\s*(\[.*\])\s*$", re.MULTILINE)
COPYBARA_STATUS_AXIOMS_RE = re.compile(r"(?m)^  axioms:(?: \[\]$|\r?\n    - )")


def canonicalize_status_axioms(raw_axioms: Sequence[str]) -> list[str]:
  """Deduplicates, strips `.megatheoremAx`, validates, and canonically orders axioms."""
  cleaned: set[str] = set()
  for raw in raw_axioms:
    if not isinstance(raw, str):
      raise ValueError(f"status.axioms entry must be str, got {type(raw).__name__}")
    item = raw.strip()
    if item.endswith(".megatheoremAx") and item.startswith("PaperLib."):
      item = item[: -len(".megatheoremAx")]
    if not item:
      raise ValueError("status.axioms entry must be non-empty")
    cleaned.add(item)
  ordered = [a for a in STANDARD_LEAN_AXIOMS if a in cleaned]
  ordered.extend(sorted(a for a in cleaned if a not in STANDARD_LEAN_AXIOMS))
  errs: list[str] = []
  validate_status_axioms(ordered, "$.status.axioms", errs)
  if errs:
    raise ValueError("; ".join(errs))
  return ordered


def parse_axioms_used_output(output: str) -> list[str] | None:
  """Parses union of `axioms-used: [...]` lines emitted by `scripts/Axioms.lean`."""
  matches = _AXIOMS_USED_LINE_RE.findall(output)
  if not matches:
    return None
  combined: list[str] = []
  for raw_json in matches:
    parsed = json.loads(raw_json)
    if not isinstance(parsed, list) or not all(isinstance(x, str) for x in parsed):
      raise ValueError(f"malformed axioms-used payload: {raw_json!r}")
    combined.extend(parsed)
  return canonicalize_status_axioms(combined)


def format_status_axioms_block(axioms: Sequence[str]) -> list[str]:
  """Formats canonical 2-space-indented `status.axioms` lines matching Copybara."""
  ordered = canonicalize_status_axioms(axioms)
  if not ordered:
    return ["  axioms: []"]
  lines = ["  axioms:"]
  for item in ordered:
    rendered = item if _PLAIN_YAML_AXIOM_RE.fullmatch(item) else json.dumps(item, ensure_ascii=False)
    lines.append(f"    - {rendered}")
  return lines


def stamp_status_axioms_text(yaml_text: str, axioms: Sequence[str]) -> str:
  """Stamps canonical paper-level `status.axioms` into `yaml_text` in place."""
  new_block = format_status_axioms_block(axioms)
  has_trailing_nl = yaml_text.endswith("\n") or not yaml_text
  lines = yaml_text.splitlines()
  status_idx: int | None = None
  for idx, line in enumerate(lines):
    if re.match(r"^status:\s*(?:#.*)?$", line):
      status_idx = idx
      break
  if status_idx is None:
    raise ValueError("formalization.yaml lacks top-level `status:` mapping")
  status_end = len(lines)
  for idx in range(status_idx + 1, len(lines)):
    s = lines[idx]
    if s.strip() and not s.lstrip().startswith("#") and not s.startswith(" "):
      status_end = idx
      break

  # Strip any existing 2-space `  axioms:` entry (inline or block list) inside `status:`.
  body: list[str] = []
  i = status_idx + 1
  while i < status_end:
    if re.match(r"^  axioms:(?:\s|$)", lines[i]):
      i += 1
      while i < status_end:
        nxt = lines[i]
        if not nxt.strip():
          # Keep blank separator line before next key/section.
          break
        if nxt.startswith("    ") or re.match(r"^  -\s", nxt):
          i += 1
          continue
        break
      continue
    body.append(lines[i])
    i += 1

  # Insert right after `  scope:` (including any multiline continuation), else at top of `status:`.
  insert_at = 0
  for j, bline in enumerate(body):
    if re.match(r"^  scope:(?:\s|$)", bline):
      k = j + 1
      while k < len(body) and body[k].startswith("    "):
        k += 1
      insert_at = k
      break
  updated_body = [*body[:insert_at], *new_block, *body[insert_at:]]
  out_lines = [*lines[: status_idx + 1], *updated_body, *lines[status_end:]]
  rendered = "\n".join(out_lines) + ("\n" if has_trailing_nl else "")
  if not COPYBARA_STATUS_AXIOMS_RE.search(rendered):
    raise ValueError("stamped status.axioms failed Copybara format check")
  return rendered


def validate_status_axioms(val: Any, path: str, errs: list[str]) -> None:
  """Validates paper-level `status.axioms` (standard Lean axioms + resolved PaperLib megatheorems)."""
  if not isinstance(val, list):
    errs.append(f"{path}: expected list of strings, got `{type(val).__name__}`.")
    return
  seen: set[str] = set()
  for i, item in enumerate(val):
    if not _is_nonempty_str(item) or item != item.strip():
      errs.append(f"{path}[{i}]: must be a trimmed non-empty string, got {item!r}.")
      continue
    if item in seen:
      errs.append(f"{path}[{i}]: duplicate axiom {item!r}.")
      continue
    seen.add(item)
    if item in STANDARD_LEAN_AXIOMS:
      continue
    if (
        item in _FORBIDDEN_STATUS_AXIOMS
        or item.startswith(("_private.", "_root_.", "Papers.", "PaperLib.Meta."))
        or item.endswith(".megatheoremAx")
        or not _LEAN_AXIOM_IDENT_RE.fullmatch(item)
    ):
      errs.append(
          f"{path}[{i}]: invalid axiom {item!r} (expected standard Lean axiom or resolved PaperLib megatheorem name)."
      )


def validate_formalization_yaml(
    data: Any,
    *,
    require_landed_clean: bool = True,
    require_intake_license: bool = False,
    is_root: bool = False,
) -> list[str]:
  """Validates parsed `data` against official `v0.4.schema.json` + Formal Papers `v0.4` profile."""
  if not isinstance(data, Mapping):
    return [f"$: formalization.yaml root must be a YAML mapping, got `{type(data).__name__}`."]

  errs: list[str] = []

  def closed(obj: Mapping[str, Any], key_path: tuple[str, ...], path: str) -> None:
    _check_closed_keys(obj, _PATH_KEY_ORDERS[key_path], path, errs)

  def req_str(obj: Mapping[str, Any], key: str, path: str) -> None:
    if not _is_nonempty_str(obj.get(key)):
      errs.append(f"{path}.{key}: must be a non-empty string.")

  def opt_str(obj: Mapping[str, Any], key: str, path: str) -> None:
    if key in obj and not _is_nonempty_str(obj[key]):
      errs.append(f"{path}.{key}: must be a non-empty string.")

  def opt_url(obj: Mapping[str, Any], key: str, path: str) -> bool:
    if key not in obj:
      return False
    ok = isinstance(obj[key], str) and _is_valid_http_url(obj[key])
    if not ok:
      errs.append(f"{path}.{key}: must be a valid http(s) URL, got {obj[key]!r}.")
    return ok

  def check_enum(
      obj: Mapping[str, Any], key: str, allowed: tuple[str, ...], path: str, *, required: bool = False
  ) -> None:
    if (required or key in obj) and obj.get(key) not in allowed:
      errs.append(f"{path}.{key}: must be one of {allowed}, got {obj.get(key)!r}.")

  closed(data, (), "$")
  _scan_hygiene(data, "$", errs, check_keys=False)
  errs.extend(f"SCHEMA_V04: {se}" for se in validate_against_official_v04_schema(data))

  if not isinstance(ver := data.get("version"), str) or ver != SCHEMA_VERSION:
    errs.append(f"$.version: must be exact string {SCHEMA_VERSION!r}, got {ver!r}.")

  if isinstance(proj := data.get("project"), Mapping):
    closed(proj, ("project",), "$.project")
    req_str(proj, "name", "$.project")
    req_str(proj, "description", "$.project")
    if "authors" in proj:
      _check_str_list(proj["authors"], "$.project.authors", errs, min_items=1)
    if "responsible_maintainers" in proj:
      _check_str_list(proj["responsible_maintainers"], "$.project.responsible_maintainers", errs)
    if not _is_nonempty_str(proj_lic := proj.get("license")):
      errs.append("$.project.license: must be a non-empty string.")
    elif proj_lic != DEFAULT_PROJECT_LICENSE:
      errs.append(f"$.project.license: must be {DEFAULT_PROJECT_LICENSE!r}, got {proj_lic!r}.")
    opt_url(proj, "url", "$.project")
    opt_str(proj, "lean_toolchain", "$.project")

  if isinstance(repo_obj := data.get("repository"), Mapping):
    closed(repo_obj, ("repository",), "$.repository")
    check_enum(repo_obj, "role", CANONICAL_REPOSITORY_ROLES, "$.repository")
    if isinstance(sf := repo_obj.get("substantive_formalization"), Mapping):
      closed(sf, ("repository", "substantive_formalization"), "$.repository.substantive_formalization")
      req_str(sf, "id", "$.repository.substantive_formalization")
      opt_str(sf, "revision", "$.repository.substantive_formalization")

  sources = data.get("sources") if isinstance(data.get("sources"), list) else ()
  for idx, src in enumerate(sources):
    if not isinstance(src, Mapping):
      continue
    sp = f"$.sources[{idx}]"
    closed(src, ("sources", "[]"), sp)
    if is_root:
      if idx == 0 and src.get("type") != "literature":
        errs.append(
            f"{sp}.type: repo-root manifest must use `'literature'`, got {src.get('type')!r}."
        )
      continue
    for req_k in (
        "title", "authors", "id", "type", "relationship",
        "license", "author_endorsement", "year", "source_category",
    ):
      if req_k not in src:
        errs.append(f"{sp}: missing required key `{req_k}`.")
    lic = src.get("license")
    if (
        src.get("source_category") in (
            "arxiv",
            "journals",
        )
        or "arxiv" in src
        or "doi" in src
        or (isinstance(lic, str) and requires_cc_attribution(lic))
    ) and "url" not in src:
      errs.append(f"{sp}: missing required key `url`.")

    opt_str(src, "title", sp)
    opt_str(src, "id", sp)
    authors_list = (
        _check_str_list(src["authors"], f"{sp}.authors", errs, min_items=1)
        if "authors" in src
        else []
    )
    if "contributors" in src:
      if not isinstance(contribs := src["contributors"], list):
        errs.append(f"{sp}.contributors: must be a YAML array.")
      else:
        for c_idx, c_item in enumerate(contribs):
          if isinstance(c_item, Mapping):
            cp = f"{sp}.contributors[{c_idx}]"
            closed(c_item, ("sources", "[]", "contributors", "[]"), cp)
            req_str(c_item, "name", cp)
            req_str(c_item, "role", cp)

    for ek, allowed in (
        ("type", CANONICAL_SOURCE_TYPES),
        ("source_category", CANONICAL_SOURCE_CATEGORIES),
        ("relationship", CANONICAL_SOURCE_RELATIONSHIPS),
        ("author_endorsement", CANONICAL_AUTHOR_ENDORSEMENTS),
    ):
      check_enum(src, ek, allowed, sp)

    valid_lic = isinstance(lic, str) and lic in CANONICAL_KNOWN_LICENSES
    allowed_intake = is_allowed_source_license(lic) if valid_lic else False
    if "license" in src and not valid_lic:
      errs.append(
          f"{sp}.license: invalid license {lic!r}; must be a canonical SPDX/"
          f"LicenseRef identifier ({', '.join(CANONICAL_SOURCE_LICENSES)})."
      )
    elif valid_lic and require_intake_license and not allowed_intake:
      errs.append(f"{sp}.license: license `{lic}` is disallowed by Formal Papers source policy.")

    if "year" in src:
      yr = src["year"]
      if not _is_strict_int(yr):
        errs.append(
            f"{sp}.year: must be an integer ({MIN_SOURCE_YEAR}..{MAX_SOURCE_YEAR}), "
            f"got `{type(yr).__name__}` ({yr!r})."
        )
      elif yr == 0 or not (MIN_SOURCE_YEAR <= yr <= MAX_SOURCE_YEAR):
        errs.append(
            f"{sp}.year: {yr} out of valid range [{MIN_SOURCE_YEAR}, {MAX_SOURCE_YEAR}] (non-zero; negative for BCE)."
        )

    opt_url(src, "url", sp)
    if opt_url(src, "license_url", sp) and valid_lic:
      if (mapped := _match_single_license_token(src["license_url"])) and mapped != lic:
        errs.append(
            f"{sp}.license_url: URL {src['license_url']!r} maps to `{mapped}`, "
            f"conflicting with license `{lic}`."
        )

    for fk, pat, desc in (
        ("arxiv", _ARXIV_ID_RE, "a canonical arXiv ID without `arXiv:` prefix or `vN` suffix"),
        ("arxiv_version", _ARXIV_VERSION_RE, "matching `v<N>` (e.g. 'v2')"),
        ("doi", _DOI_RE, "a canonical DOI starting with `10.` (no URL prefix)"),
        ("isbn", _ISBN_RE, "a valid ISBN-10/ISBN-13 string"),
        ("language", _LANGUAGE_RE, "a canonical ISO/BCP-47 language code (e.g. 'en', 'fr')"),
    ):
      if fk in src and (not isinstance(src[fk], str) or not pat.match(src[fk])):
        errs.append(f"{sp}.{fk}: must be {desc}, got {src[fk]!r}.")

    src_cat_norm = str(src.get("source_category") or "").strip().lower()
    src_rel_norm = str(src.get("relationship") or "").strip().lower()
    src_id_str = src["id"].strip() if isinstance(src.get("id"), str) else ""
    src_url_str = src["url"].strip() if isinstance(src.get("url"), str) else ""
    id_ax_m = (
        _ARXIV_SOURCE_URL_OR_ID_RE.fullmatch(src_id_str)
        if src_id_str.lower().startswith("arxiv:")
        else None
    )
    url_ax_m = (
        _ARXIV_SOURCE_URL_OR_ID_RE.fullmatch(src_url_str)
        if src_url_str.lower().startswith(("http://", "https://"))
        else None
    )
    is_arxiv_entry = (
        src_cat_norm == "arxiv"
        or "arxiv" in src
        or id_ax_m is not None
        or url_ax_m is not None
    )
    if is_arxiv_entry and src_rel_norm != "background":
      if "arxiv_version" not in src:
        errs.append(
            f"{sp}.arxiv_version: required for arXiv sources (matching `v<N>`, e.g. 'v1')."
        )
      elif isinstance(src["arxiv_version"], str) and _ARXIV_VERSION_RE.match(src["arxiv_version"]):
        pinned_av = src["arxiv_version"]
        for field_k, ax_m in (("id", id_ax_m), ("url", url_ax_m)):
          if ax_m is not None and ax_m.group(2) and ax_m.group(2).lower() != pinned_av:
            errs.append(
                f"{sp}.{field_k}: explicit arXiv version {ax_m.group(2).lower()!r} "
                f"conflicts with {sp}.arxiv_version {pinned_av!r}."
            )

    for df in ("submitted_date", "updated_date"):
      if df in src and (not isinstance(src[df], str) or not _is_valid_iso_date(src[df])):
        errs.append(f"{sp}.{df}: must be a valid ISO date `YYYY-MM-DD`, got {src[df]!r}.")

    for opt_k in ("venue", "location", "note"):
      opt_str(src, opt_k, sp)

    if valid_lic and lic == "LicenseRef-PublicDomain":
      errs.extend(validate_public_domain_source_entry(src, field_prefix=sp, index=idx))
    elif valid_lic and requires_cc_attribution(lic):
      if isinstance(t := src.get("title"), str) and _PLACEHOLDER_AUTHOR_RE.match(t.strip()):
        errs.append(
            f"{sp}.title: CC_BY_ATTRIBUTION_INCOMPLETE: `{lic}` requires a "
            f"real source title, not placeholder {t!r}."
        )
      for a_idx, au in enumerate(authors_list):
        if _PLACEHOLDER_AUTHOR_RE.match(au.strip()):
          errs.append(
              f"{sp}.authors[{a_idx}]: CC_BY_ATTRIBUTION_INCOMPLETE: `{lic}` "
              f"requires real author attribution, not placeholder {au!r}."
          )

  if isinstance(cls_obj := data.get("classification"), Mapping):
    closed(cls_obj, ("classification",), "$.classification")
    for ck, pat, label in (
        ("arxiv", _ARXIV_CATEGORY_RE, "arXiv category"),
        ("msc2020", _MSC2020_RE, "MSC2020 code"),
    ):
      if ck in cls_obj:
        for c_idx, val in enumerate(_check_str_list(cls_obj[ck], f"$.classification.{ck}", errs)):
          if not pat.match(val):
            errs.append(f"$.classification.{ck}[{c_idx}]: invalid {label} {val!r}.")

  for r_idx, rel in enumerate(
      data.get("related_formalizations")
      if isinstance(data.get("related_formalizations"), list)
      else ()
  ):
    if isinstance(rel, Mapping):
      rp = f"$.related_formalizations[{r_idx}]"
      closed(rel, ("related_formalizations", "[]"), rp)
      req_str(rel, "id", rp)
      opt_str(rel, "name", rp)
      check_enum(rel, "relationship", CANONICAL_RELATED_RELATIONSHIPS, rp, required=True)
      opt_url(rel, "url", rp)
      opt_str(rel, "note", rp)

  if isinstance(auto := data.get("automation"), Mapping):
    closed(auto, ("automation",), "$.automation")
    for m_idx, m_obj in enumerate(
        auto.get("methods") if isinstance(auto.get("methods"), list) else ()
    ):
      if isinstance(m_obj, Mapping):
        mp = f"$.automation.methods[{m_idx}]"
        closed(m_obj, ("automation", "methods", "[]"), mp)
        check_enum(m_obj, "method", CANONICAL_AUTOMATION_METHODS, mp, required=True)
        if "models" in m_obj:
          _check_str_list(m_obj["models"], f"{mp}.models", errs)
        for sk in ("framework", "tool_setup", "prompting_notes"):
          opt_str(m_obj, sk, mp)
        if isinstance(cost := m_obj.get("cost"), Mapping):
          closed(cost, ("automation", "methods", "[]", "cost"), f"{mp}.cost")
          for ck in _PATH_KEY_ORDERS[("automation", "methods", "[]", "cost")]:
            if ck in cost and not (_is_nonempty_str(cost[ck]) or _is_strict_number(cost[ck])):
              errs.append(f"{mp}.cost.{ck}: must be a non-empty string or number.")
    if "spend_usd" in auto and not (
        _is_nonempty_str(auto["spend_usd"]) or _is_strict_number(auto["spend_usd"])
    ):
      errs.append("$.automation.spend_usd: must be a non-empty string or number.")
    opt_str(auto, "notes", "$.automation")

  if "status" not in data:
    if require_landed_clean:
      errs.append("$.status: missing required `status` section.")
  elif isinstance(st := data["status"], Mapping):
    closed(st, ("status",), "$.status")
    opt_str(st, "scope", "$.status")
    if "axioms" in st:
      if is_root:
        errs.append("$.status.axioms: repo-root PaperLib manifest must omit `status.axioms`.")
      else:
        validate_status_axioms(st["axioms"], "$.status.axioms", errs)
    for sf in ("sorry_count", "sorry_in_definitions"):
      if sf not in st:
        if require_landed_clean:
          errs.append(f"$.status.{sf}: missing required integer field `{sf}`.")
      elif not _is_strict_int(st[sf]) or st[sf] < 0:
        errs.append(f"$.status.{sf}: must be a non-negative integer, got {st[sf]!r}.")
      elif require_landed_clean and st[sf] != 0:
        errs.append(f"$.status.{sf}: landed formalization must have `{sf}: 0`, got {st[sf]}.")
    for mr_idx, mr in enumerate(
        st.get("main_results") if isinstance(st.get("main_results"), list) else ()
    ):
      if isinstance(mr, Mapping):
        mrp = f"$.status.main_results[{mr_idx}]"
        closed(mr, ("status", "main_results", "[]"), mrp)
        if require_landed_clean and _is_strict_int(mr.get("sorry_count")) and mr["sorry_count"]:
          errs.append(
              f"{mrp}.sorry_count: landed result must have `sorry_count: 0`, got {mr['sorry_count']}."
          )
        for ld_idx, ld in enumerate(
            mr.get("literature_dependencies")
            if isinstance(mr.get("literature_dependencies"), list)
            else ()
        ):
          if isinstance(ld, Mapping):
            closed(
                ld,
                ("status", "main_results", "[]", "literature_dependencies", "[]"),
                f"{mrp}.literature_dependencies[{ld_idx}]",
            )

  if isinstance(fid := data.get("fidelity"), Mapping):
    closed(fid, ("fidelity",), "$.fidelity")
    opt_str(fid, "divergences", "$.fidelity")

  if isinstance(rev := data.get("review"), Mapping):
    closed(rev, ("review",), "$.review")
    check_enum(rev, "status", CANONICAL_REVIEW_STATUSES, "$.review", required=True)
    if "reviewers" in rev:
      _check_str_list(rev["reviewers"], "$.review.reviewers", errs)
    opt_str(rev, "notes", "$.review")

  if "alignment" in data:
    _scan_hygiene(data["alignment"], "$.alignment", errs, check_keys=True)
  opt_str(data, "acknowledgements", "$")
  return errs


def _slug_to_mod_id(slug: str) -> str:
  return re.sub(r"[^A-Za-z0-9]+", "_", slug.strip()).strip("_")


def check_paper_manifest_lean_sync(
    repo_root: Path, slug: str, data: Mapping[str, Any] | None = None
) -> list[str]:
  """Verifies paper `formalization.yaml` `sorry_count: 0` matches `.lean` files."""
  fyaml = repo_root / "Papers" / slug / FORMALIZATION_YAML_FILENAME
  fyaml_rel = f"Papers/{slug}/{FORMALIZATION_YAML_FILENAME}"
  if not fyaml.is_file():
    root_fyaml = repo_root / FORMALIZATION_YAML_FILENAME
    if root_fyaml.is_file() and (repo_root / "Papers").is_dir() and not (repo_root / "PaperLib").is_dir():
      fyaml = root_fyaml
      fyaml_rel = FORMALIZATION_YAML_FILENAME
  doc = data
  if doc is None:
    if not fyaml.is_file():
      return []
    try:
      doc = load_formalization_yaml_file(fyaml)
    except (OSError, FormalizationYamlError):
      return []
  if fyaml_rel == FORMALIZATION_YAML_FILENAME and _is_paperlib_root_manifest(fyaml.resolve(), doc):
    return []
  status = doc.get("status")
  if not isinstance(status, Mapping) or status.get("sorry_count") != 0:
    return []
  pdir = repo_root / "Papers" / slug
  if not pdir.is_dir():
    mod_id = _slug_to_mod_id(slug)
    if mod_id and (repo_root / "Papers" / mod_id).is_dir():
      pdir = repo_root / "Papers" / mod_id
  lean_files = sorted(pdir.rglob("*.lean")) if pdir.is_dir() else []
  if not lean_files:
    return []
  scripts_dir = str(Path(__file__).resolve().parent)
  if scripts_dir not in sys.path:
    sys.path.insert(0, scripts_dir)
  import lean_source  # noqa: PLC0415

  sorry_count = 0
  for fpath in lean_files:
    try:
      text = fpath.read_text(encoding="utf-8", errors="replace")
    except OSError:
      continue
    sorry_count += len(_SORRY_TOKEN_RE.findall(lean_source.strip_comments_and_strings(text)))
  if sorry_count > 0:
    return [
        f"{fyaml_rel}: SORRY_COUNT_MISMATCH: claims `sorry_count: 0`, "
        f"but Lean source scan found {sorry_count} `sorry`/`admit` token(s)."
    ]
  return []


def _is_paperlib_root_manifest(resolved: Path, data: Mapping[str, Any]) -> bool:
  """Returns True only for the repo-root `PaperLib` manifest, never standalone work packages."""
  parent = resolved.parent
  if (
      resolved.name != FORMALIZATION_YAML_FILENAME
      or parent.parent.name == "Papers"
      or (parent / "Papers").is_dir()
  ):
    return False
  proj = data.get("project")
  return (
      (parent / "PaperLib").is_dir()
      or (parent / "PaperLib.lean").is_file()
      or (isinstance(proj, Mapping) and proj.get("name") == "PaperLib")
  )


def validate_formalization_yaml_file(
    path: Path,
    *,
    require_landed_clean: bool = True,
    require_intake_license: bool = False,
    repo_root: Path | None = None,
    is_root: bool | None = None,
) -> tuple[dict[str, Any] | None, list[str]]:
  """Reads, parses, and validates a `formalization.yaml` file on disk."""
  try:
    data = load_formalization_yaml(path.read_bytes())
  except OSError as exc:
    return None, [f"Could not read {path}: {exc}"]
  except FormalizationYamlError as exc:
    return None, [str(exc)]

  resolved = path.resolve()
  eff_root = _is_paperlib_root_manifest(resolved, data) if is_root is None else is_root
  errs = validate_formalization_yaml(
      data,
      require_landed_clean=require_landed_clean,
      require_intake_license=False if eff_root else require_intake_license,
      is_root=eff_root,
  )
  in_papers = not eff_root and resolved.parent.parent.name == "Papers"
  in_standalone_pkg = (
      not eff_root
      and not in_papers
      and (resolved.parent / "Papers").is_dir()
      and not (resolved.parent / "PaperLib").is_dir()
  )
  pkg_slug = ""
  if in_papers:
    pkg_slug = resolved.parent.name
  elif in_standalone_pkg:
    proj = data.get("project")
    pkg_slug = str(proj.get("name") or "").strip() if isinstance(proj, Mapping) else ""
    pkg_slug = pkg_slug.removeprefix("Papers.").strip("«»")
    if not pkg_slug:
      pkg_slug = resolved.parent.name
  if require_intake_license and (in_papers or in_standalone_pkg):
    for si, se in enumerate(data.get("sources") or ()):
      if isinstance(se, Mapping) and se.get("license") == "LicenseRef-PublicDomain":
        for pe in validate_public_domain_source_entry(
            se, field_prefix=f"$.sources[{si}]", slug=pkg_slug, index=si
        ):
          if pe not in errs:
            errs.append(pe)
  if not errs and repo_root is not None and (in_papers or in_standalone_pkg):
    errs.extend(check_paper_manifest_lean_sync(repo_root.resolve(), pkg_slug, data=data))
  return data, errs


def _author_surnames(authors: Sequence[str]) -> list[str]:
  out: list[str] = []
  for au in authors:
    cleaned = re.sub(r",?\s*(?:Jr\.?|Sr\.?|II|III|IV|V)$", "", au.strip(), flags=re.IGNORECASE)
    parts = [t for p in cleaned.split() if (t := p.strip(".,;:()[]{}"))]
    if parts and len(parts[-1]) >= 2:
      out.append(parts[-1].lower())
  return out


def check_readme_cc_attribution_from_yaml(
    readme_text: str, yaml_data: Mapping[str, Any], *, slug: str = "<slug>"
) -> list[str]:
  """Cross-checks `Papers/<slug>/README.md` attribution against `CC-BY(-SA)` `sources[]`."""
  if not isinstance(sources := yaml_data.get("sources"), list):
    return []
  lower = readme_text.lower()
  errs: list[str] = []
  for src in sources:
    if not isinstance(src, Mapping):
      continue
    lic = src.get("license")
    if (
        not isinstance(lic, str)
        or not requires_cc_attribution(lic)
        or is_non_commercial_license(lic)
        or "-ND-" in lic
    ):
      continue
    canon_url = CANONICAL_LICENSE_URLS[lic]
    missing: list[str] = []
    if _normalize_url_host_path(canon_url) not in lower:
      missing.append(f"license URL `{canon_url}`")

    arxiv_id = str(src.get("arxiv") or "").strip()
    doi = str(src.get("doi") or "").strip()
    src_url = str(src.get("url") or "").strip()
    if arxiv_id:
      if f"arxiv.org/abs/{arxiv_id.lower()}" not in lower:
        missing.append(f"source URL `https://arxiv.org/abs/{arxiv_id}`")
    elif doi:
      if doi.lower() not in lower and (not src_url or src_url.lower() not in lower):
        missing.append(f"source DOI/URL `https://doi.org/{doi}`")
    elif src_url:
      url_hp = _normalize_url_host_path(src_url)
      if src_url.lower() not in lower and (not url_hp or url_hp not in lower):
        missing.append(f"source URL `{src_url}`")

    if isinstance(authors := src.get("authors"), list):
      str_authors = [a for a in authors if _is_nonempty_str(a)]
      if (
          str_authors
          and not any(a.lower() in lower for a in str_authors)
          and not any(sn in lower for sn in _author_surnames(str_authors))
      ):
        missing.append(f"author attribution (`{str_authors[0]}`)")

    for pat, msg in (
        (r"copyright|©|\(c\)", "copyright notice (`Copyright (c) <year> ...`)"),
        (
            r"without\s+warrant|disclaimer\s+of\s+warrant",
            "disclaimer-of-warranties reference (`provided without warranties`)",
        ),
        (
            r"\badapt(?:ed|ation)\b|\bmodif(?:ied|ications?)\b",
            "modification/adaptation notice (`adapted` / `Modifications:`)",
        ),
        (r"endorsement", "non-endorsement notice (`no endorsement ... is implied`)"),
    ):
      if not re.search(pat, lower):
        missing.append(msg)
    if requires_cc_share_alike(lic) and not re.search(r"share[\s-]?alike", lower):
      missing.append("ShareAlike notice (`ShareAlike`)")

    if missing:
      label = re.sub(r"^CC-(BY(?:-SA)?)-", r"CC \1 ", lic)
      errs.append(
          f"source paper is licensed under {label} (requires attribution per "
          f"`Papers/{slug}/formalization.yaml`), missing: {', '.join(missing)}. "
          f"Fix: run `python3 scripts/prepare_source.py --slug {slug} --offline "
          "--print-attribution` and paste the block."
      )
  return errs


# ---------------------------------------------------------------------------
# Canonical `v0.4` record builder & re-run merger
# ---------------------------------------------------------------------------


def _infer_year(
    *,
    year: int | None = None,
    submitted_date: str = "",
    updated_date: str = "",
    arxiv_id: str = "",
) -> int | None:
  if _is_strict_int(year) and year is not None and year != 0 and MIN_SOURCE_YEAR <= year <= MAX_SOURCE_YEAR:
    return year
  for dt_str in (submitted_date, updated_date):
    if (m := re.match(r"^(\d{4})\b", (dt_str or "").strip())) and (
        MIN_ISO_DATE_YEAR <= (yr := int(m.group(1))) <= MAX_SOURCE_YEAR
    ):
      return yr
  aid = re.sub(r"v\d+$", "", (arxiv_id or "").strip(), flags=re.IGNORECASE)
  if (m := re.match(r"^(\d{2})(\d{2})\.\d{4,5}$", aid)) and 1 <= int(m.group(2)) <= 12:
    yy = int(m.group(1))
    return 2000 + yy if yy < 90 else 1900 + yy
  if (m := re.match(r"^[a-z-]+(?:\.[A-Za-z]{2})?/(\d{2})(\d{2})\d{3}$", aid)) and (
      1 <= int(m.group(2)) <= 12
  ):
    yy = int(m.group(1))
    return 1900 + yy if yy >= 91 else 2000 + yy
  return None


def _default_project_description(title: str, source_id: str) -> str:
  return f'Lean 4 formalization of "{_collapse_ws(title)}" ({source_id}).'


def build_formalization_record(
    *,
    slug: str, title: str, authors: str | Sequence[str],
    raw_license: str = "", license_url: str = "",
    source_category: str = "", source_type: str = "", source_id: str = "", url: str = "",
    year: int | None = None, arxiv_id: str = "", arxiv_version: str = "",
    submitted_date: str = "", updated_date: str = "",
    doi: str = "", venue: str = "", language: str = "",
    arxiv_categories: Sequence[str] = (), msc2020_codes: Sequence[str] = (),
    project_name: str = "",
    related_formalizations: Sequence[Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
  """Constructs and validates a canonical `formalization.yaml` (`v0.4`) dict."""
  clean_arxiv = re.sub(r"^arXiv:", "", (arxiv_id or "").strip(), flags=re.IGNORECASE)
  ver_from_id = ""
  if m_ver := re.search(r"(v[1-9]\d*)$", clean_arxiv, flags=re.IGNORECASE):
    ver_from_id, clean_arxiv = m_ver.group(1).lower(), clean_arxiv[: m_ver.start()]
  eff_ver = (arxiv_version or ver_from_id).strip().lower()
  clean_doi = re.sub(
      r"^(?:https?://(?:dx\.)?doi\.org/|doi:)", "", (doi or "").strip(), flags=re.IGNORECASE
  ).strip()

  eff_category = (source_category or "").strip().lower() or (
      "arxiv" if clean_arxiv else "journals" if clean_doi else "other"
  )
  eff_type = (source_type or "").strip().lower() or (
      "book" if eff_category == "books"
      else "article" if eff_category in (
          "arxiv",
          "journals",
      )
      else "other"
  )
  eff_id = (source_id or "").strip() or (
      f"arxiv:{clean_arxiv}" if clean_arxiv
      else f"doi:{clean_doi}" if clean_doi
      else slug.strip()
  )
  doi_head = re.split(r"[\s,;]+", clean_doi)[0]
  eff_url = (url or "").strip() or (
      f"https://arxiv.org/abs/{clean_arxiv}" if clean_arxiv
      else f"https://doi.org/{doi_head}" if clean_doi
      else ""
  )

  sd_clean = s if (s := (submitted_date or "").strip()) and _is_valid_iso_date(s) else ""
  ud_clean = s if (s := (updated_date or "").strip()) and _is_valid_iso_date(s) else ""
  eff_year = _infer_year(
      year=year, submitted_date=sd_clean, updated_date=ud_clean, arxiv_id=clean_arxiv
  )
  if eff_year is None:
    raise FormalizationYamlError(
        f"Cannot determine valid publication/submission year ({MIN_SOURCE_YEAR}.."
        f"{MAX_SOURCE_YEAR}) for slug {slug!r}; supply --year or submitted_date."
    )

  spdx = normalize_license_to_v04(
      raw_license,
      license_url=license_url,
      submitted_date=sd_clean if clean_arxiv else "",
      year=eff_year if clean_arxiv else None,
  )
  if not (clean_title := decode_tex_accents(_collapse_ws(title), strip_protective_braces=False)):
    raise FormalizationYamlError(f"Missing non-empty source title for {slug!r}.")
  if not (authors_list := split_authors_to_list(authors)):
    raise FormalizationYamlError(f"Missing non-empty source authors list for {slug!r}.")

  src_entry: dict[str, Any] = {
      "title": clean_title,
      "authors": authors_list,
      "id": eff_id,
      "type": eff_type,
      "source_category": eff_category,
      "relationship": "formalizes",
      "author_endorsement": "not-contacted",
      "license": spdx,
      "year": eff_year,
      **{
          k: v
          for k, v in (
              ("license_url", canonical_license_url_for_v04(spdx, raw_license_url=license_url)),
              ("url", eff_url),
              ("arxiv", clean_arxiv),
              ("arxiv_version", eff_ver if _ARXIV_VERSION_RE.match(eff_ver) else ""),
              ("submitted_date", sd_clean),
              ("updated_date", ud_clean),
              ("doi", clean_doi),
              ("venue", decode_tex_accents(_collapse_ws(venue), strip_protective_braces=True)),
              ("language", (language or "").strip()),
          )
          if v
      },
  }

  raw_rels = DEFAULT_RELATED_FORMALIZATIONS if related_formalizations is None else related_formalizations
  rel_list: list[dict[str, Any]] = []
  for r in raw_rels:
    rd = dict(r)
    if "id" not in rd:
      fb = next((str(rd[k]).strip() for k in ("url", "name") if _is_nonempty_str(rd.get(k))), "")
      if fb:
        rd["id"] = fb
    rel_list.append(rd)

  models = [s for m in DEFAULT_AUTOMATION_MODELS if (s := str(m).strip())]
  cls_dict = {
      k: vals
      for k, seq in (("arxiv", arxiv_categories), ("msc2020", msc2020_codes))
      if (vals := [c.strip() for c in seq if c.strip()])
  }
  record: dict[str, Any] = {
      "version": SCHEMA_VERSION,
      "project": {
          "name": (project_name or f"Papers.{slug.strip()}").strip(),
          "description": _default_project_description(clean_title, eff_id),
          "authors": list(DEFAULT_PROJECT_AUTHORS),
          "license": DEFAULT_PROJECT_LICENSE,
      },
      "sources": [src_entry],
      **({"classification": cls_dict} if cls_dict else {}),
      "related_formalizations": rel_list,
      "automation": {"methods": [{"method": "autonomous", **({"models": models} if models else {})}]},
      "status": {"sorry_count": 0, "sorry_in_definitions": 0},
      "review": {"status": "agent-reviewed"},
  }
  if errs := validate_formalization_yaml(record, require_landed_clean=True):
    raise FormalizationYamlError(
        "Constructed formalization.yaml failed v0.4 validation:\n  - " + "\n  - ".join(errs)
    )
  return record


_README_VERSION_NOTICE_LINE_RE = re.compile(
    r"(?m)^>[ \t]*This formalization is of [^\n]*\[`?formalization\.yaml`?\]\(formalization\.yaml\)"
    r"[^\n]*Any remarks here refer only to our attempt to formalize th(?:is|ese) specific versions?\.[ \t]*$"
)
_ARXIV_SOURCE_URL_OR_ID_RE = re.compile(
    r"(?i)^(?:arxiv:|https?://(?:export\.)?arxiv\.org/(?:abs|pdf|e-print)/)"
    r"([0-9]{4}\.[0-9]{4,5}|[a-z-]+/[0-9]{7})(v[1-9][0-9]*)?(?:\.pdf)?/?$"
)
_ARXIV_VER_ONLY_RE = re.compile(r"^[vV]([1-9][0-9]*)$")
_HTML_COMMENT_BLOCK_RE = re.compile(r"^\s*<!--.*?-->[ \t]*\r?\n?", re.DOTALL)


def _extract_source_arxiv(src: Mapping[str, Any]) -> tuple[str, str, bool]:
  """Returns `(arxiv_id, arxiv_version, is_arxiv)` from a `formalization.yaml` source mapping."""
  aid = ""
  ver = ""
  raw_ver = str(src.get("arxiv_version") or "").strip()
  if m_v := _ARXIV_VER_ONLY_RE.fullmatch(raw_ver):
    ver = f"v{m_v.group(1)}"
  raw_ax = re.sub(r"(?i)^arxiv:", "", str(src.get("arxiv") or "").strip())
  if raw_ax:
    if m_av := re.search(r"([vV][1-9][0-9]*)$", raw_ax):
      ver = ver or m_av.group(1).lower()
      raw_ax = raw_ax[: m_av.start()]
    aid = raw_ax
  for field in ("url", "id"):
    val = str(src.get(field) or "").strip()
    if m_u := _ARXIV_SOURCE_URL_OR_ID_RE.fullmatch(val):
      aid = aid or m_u.group(1)
      if m_u.group(2) and not ver:
        ver = m_u.group(2).lower()
  cat = str(src.get("source_category") or "").strip().lower()
  is_arxiv = bool(aid or ver or cat == "arxiv")
  return aid, ver, is_arxiv


def format_readme_version_notice(
    sources: Sequence[Mapping[str, Any]] | None,
) -> str:
  """Renders the canonical `> This formalization is of ...` blockquote for a work `README.md`."""
  link = "[`formalization.yaml`](formalization.yaml)"
  tail_one = "Any remarks here refer only to our attempt to formalize this specific version."
  tail_many = "Any remarks here refer only to our attempt to formalize these specific versions."
  valid = [s for s in (sources or ()) if isinstance(s, Mapping)]
  primary = [
      s for s in valid
      if str(s.get("relationship") or "").strip().lower() != "background"
  ] or valid

  if len(primary) > 1:
    ax_infos = [_extract_source_arxiv(s) for s in primary]
    if all(is_ax for _, _, is_ax in ax_infos):
      if all(aid and ver for aid, ver, _ in ax_infos):
        tags = [f"`arXiv:{aid}{ver}`" for aid, ver, _ in ax_infos]
        joined = (
            f"{tags[0]} and {tags[1]}"
            if len(tags) == 2
            else ", ".join(tags[:-1]) + f", and {tags[-1]}"
        )
        return (
            f"> This formalization is of {joined} on arXiv — see {link} for details. "
            "The author(s) may have revised or updated the works since then on arXiv or "
            f"elsewhere, e.g. a journal publication. {tail_many}"
        )
      return (
          f"> This formalization is of the specific arXiv versions recorded in {link}. "
          "The author(s) may have revised or updated the works since then on arXiv or "
          f"elsewhere, e.g. a journal publication. {tail_many}"
      )
    return (
        f"> This formalization is of the specific source versions recorded in {link}. "
        "The author(s) may have revised or updated the works since then or published "
        f"newer versions elsewhere. {tail_many}"
    )

  if not primary:
    return (
        f"> This formalization is of the specific version of the work recorded in {link}. "
        "The author(s) may have revised or updated the work since then or published a "
        f"newer version elsewhere. {tail_one}"
    )

  src = primary[0]
  _, arxiv_ver, is_arxiv = _extract_source_arxiv(src)
  if is_arxiv:
    lead = (
        f"This formalization is of {arxiv_ver} of the paper on arXiv — see {link} for details."
        if arxiv_ver
        else f"This formalization is of a specific arXiv version of the paper — see {link} for details."
    )
    return (
        f"> {lead} The author(s) may have revised or updated the work since then on arXiv "
        f"or elsewhere, e.g. a journal publication. {tail_one}"
    )

  stype = str(src.get("type") or "").strip().lower()
  scat = str(src.get("source_category") or "").strip().lower()
  raw_doi = re.sub(
      r"(?i)^(?:https?://(?:dx\.)?doi\.org/|doi:)",
      "",
      str(src.get("doi") or "").strip(),
  ).strip()
  raw_isbn = re.sub(r"(?i)^isbn:\s*", "", str(src.get("isbn") or "").strip()).strip()
  venue = str(src.get("venue") or "").strip()

  if stype == "book" or scat == "books" or raw_isbn:
    lead = (
        f"This formalization is of the specific edition of the work (ISBN `{raw_isbn}`) — see {link} for details."
        if raw_isbn
        else f"This formalization is of the specific edition of the work recorded in {link}."
    )
    return (
        f"> {lead} Other editions, translations, or subsequent revisions may differ. "
        f"{tail_one}"
    )

  if (
      scat == "journals"
      or raw_doi
      or (stype in ("article", "literature", "inproceedings", "proceedings") and venue)
  ):
    lead = (
        f"This formalization is of the published version of the paper (DOI `{raw_doi}`) — see {link} for details."
        if raw_doi
        else f"This formalization is of the published version of the paper — see {link} for details."
    )
    return (
        f"> {lead} The author(s) may have revised or updated the work since then, e.g. in a "
        f"subsequent revision or extended publication. {tail_one}"
    )

  return (
      f"> This formalization is of the specific version of the work recorded in {link}. "
      "The author(s) may have revised or updated the work since then or published a "
      f"newer version elsewhere. {tail_one}"
  )


def upsert_readme_version_notice(
    readme_text: str,
    sources: Sequence[Mapping[str, Any]] | None,
) -> str:
  """Idempotently inserts or updates the canonical source-version notice in `readme_text`."""
  notice = format_readme_version_notice(sources)
  had_trailing_nl = readme_text.endswith("\n") or not readme_text
  norm = readme_text.replace("\r\n", "\n")

  if _README_VERSION_NOTICE_LINE_RE.search(norm):
    matches = list(_README_VERSION_NOTICE_LINE_RE.finditer(norm))
    first = matches[0]
    updated = norm[: first.start()] + notice + norm[first.end() :]
    for extra in reversed(matches[1:]):
      off = len(notice) - (first.end() - first.start())
      s, e = extra.start() + off, extra.end() + off
      if e < len(updated) and updated[e] == "\n":
        e += 1
      if s > 0 and e < len(updated) and updated[s - 1] == "\n" and updated[e] == "\n":
        e += 1
      updated = updated[:s] + updated[e:]
    if had_trailing_nl and not updated.endswith("\n"):
      updated += "\n"
    return updated

  # Find insertion point: immediately after the top `# ...` H1 line if present
  # (skipping any leading blank lines or leading HTML comment block), otherwise at top.
  pos = 0
  while True:
    m_ws = re.match(r"[ \t]*\n", norm[pos:])
    if m_ws:
      pos += m_ws.end()
      continue
    m_cm = _HTML_COMMENT_BLOCK_RE.match(norm[pos:])
    if m_cm:
      pos += m_cm.end()
      continue
    break

  m_h1 = re.match(r"#[ \t]+[^\n]*(?:\n|$)", norm[pos:])
  if m_h1:
    after = pos + m_h1.end()
    head = norm[:after].rstrip("\n")
    rest = norm[after:].lstrip("\n")
    out = f"{head}\n\n{notice}\n\n{rest}" if rest else f"{head}\n\n{notice}\n"
  elif pos > 0:
    head = norm[:pos].rstrip("\n")
    rest = norm[pos:].lstrip("\n")
    out = f"{head}\n\n{notice}\n\n{rest}" if rest else f"{head}\n\n{notice}\n"
  else:
    rest = norm.lstrip("\n")
    out = f"{notice}\n\n{rest}" if rest else f"{notice}\n"

  return out if had_trailing_nl else out.rstrip("\n")


def _strip_legacy_status_axioms(doc: dict[str, Any]) -> None:
  if not isinstance(st := doc.get("status"), dict):
    return
  st.pop("axioms", None)
  if isinstance(mrs := st.get("main_results"), list):
    kept = []
    for mr in mrs:
      if isinstance(mr, dict) and "axioms" in mr:
        mr.pop("axioms", None)
        if not mr:
          continue
      kept.append(mr)
    if kept or not mrs:
      st["main_results"] = kept
    else:
      st.pop("main_results", None)
  if not st:
    doc.pop("status", None)


def merge_curated_formalization_fields(
    fresh: Mapping[str, Any], existing: Mapping[str, Any]
) -> dict[str, Any]:
  """Preserves curated description, optional metadata, and review/status fields on re-run."""
  merged = json.loads(json.dumps(fresh))
  ex_srcs = existing.get("sources")
  es0 = ex_srcs[0] if isinstance(ex_srcs, list) and ex_srcs and isinstance(ex_srcs[0], Mapping) else None

  if isinstance(ex_proj := existing.get("project"), Mapping) and isinstance(
      fr_proj := merged.get("project"), dict
  ):
    old_default = (
        _default_project_description(str(es0["title"]), str(es0["id"]))
        if es0 and _is_nonempty_str(es0.get("title")) and _is_nonempty_str(es0.get("id"))
        else ""
    )
    ex_desc = ex_proj.get("description")
    if _is_nonempty_str(ex_desc) and ex_desc != old_default and _find_mojibake(ex_desc) is None:
      fr_proj["description"] = ex_desc
    ex_name = ex_proj.get("name")
    if _is_nonempty_str(ex_name):
      fr_proj["name"] = ex_name
    ex_authors = ex_proj.get("authors")
    if isinstance(ex_authors, list) and ex_authors and all(_is_nonempty_str(a) for a in ex_authors):
      fr_proj["authors"] = list(ex_authors)
    for k in ("responsible_maintainers", "url", "lean_toolchain"):
      if k in ex_proj and k not in fr_proj:
        fr_proj[k] = ex_proj[k]

  fr_srcs = merged.get("sources")
  if es0 and isinstance(fr_srcs, list) and fr_srcs and isinstance(fs0 := fr_srcs[0], dict):
    for k in (
        "arxiv_version", "doi", "isbn", "venue", "language", "location", "note", "contributors",
    ):
      if k in es0 and k not in fs0:
        fs0[k] = es0[k]
    if (
        es0.get("author_endorsement") in CANONICAL_AUTHOR_ENDORSEMENTS
        and es0.get("author_endorsement") != "not-contacted"
        and fs0.get("author_endorsement") == "not-contacted"
    ):
      fs0["author_endorsement"] = es0["author_endorsement"]
    if isinstance(ex_srcs, list) and len(ex_srcs) > 1:
      fr_srcs.extend(ex_srcs[1:])

  if isinstance(ex_cls := existing.get("classification"), Mapping) and "msc2020" in ex_cls:
    merged.setdefault("classification", {}).setdefault("msc2020", ex_cls["msc2020"])

  for k in ("related_formalizations", "automation", "status", "review", "fidelity", "alignment", "acknowledgements", "repository"):
    if k in existing:
      merged[k] = json.loads(json.dumps(existing[k]))
  _strip_legacy_status_axioms(merged)
  if isinstance(ex_auto := existing.get("automation"), Mapping):
    merged["automation"] = ex_auto
  if isinstance(ex_rel := existing.get("related_formalizations"), list) and ex_rel:
    merged["related_formalizations"] = ex_rel

  if validate_formalization_yaml(merged, require_landed_clean=False):
    return json.loads(json.dumps(fresh))
  return merged


def infer_arxiv_id_from_slug(slug: str) -> str:
  """Recovers canonical arXiv ID (no `arXiv:`/`vN`) from an `arxiv-...` slug."""
  if not (s := slug.strip()).startswith("arxiv-"):
    return ""
  rem = re.sub(r"v\d+$", "", s.removeprefix("arxiv-"), flags=re.IGNORECASE)
  if re.match(r"^\d{4}\.\d{4,5}$", rem):
    return rem
  if m := re.match(r"^([a-z-]+(?:\.[A-Za-z]{2})?)[-_](\d{7})$", rem):
    base, sep, sub = m.group(1).partition(".")
    archive = f"{base.lower()}.{sub.upper()}" if sep else base.lower()
    return f"{archive}/{m.group(2)}"
  return ""


def _cli_main(argv: Sequence[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  sub = parser.add_subparsers(dest="command", required=True)
  p_val = sub.add_parser("validate", help="Validate `formalization.yaml` (`v0.4`) file(s).")
  p_val.add_argument("paths", nargs="+", type=Path, help="`formalization.yaml` file(s).")
  p_val.add_argument("--repo-root", type=Path, default=None, help="Optional repository root.")
  args = parser.parse_args(argv)

  repo_root = args.repo_root.resolve() if args.repo_root is not None else None
  failed = 0
  for path in args.paths:
    _, errs = validate_formalization_yaml_file(path, repo_root=repo_root)
    if errs:
      failed += 1
      print(f"FAIL {path} ({len(errs)} error(s)):", file=sys.stderr)
      for err in errs:
        print(f"  - {err}", file=sys.stderr)
    else:
      print(f"OK   {path}")
  return 1 if failed else 0


if __name__ == "__main__":
  sys.exit(_cli_main())
