---
name: formalize
description: Formalizes mathematical papers, arXiv e-prints, PDFs, or LaTeX sources in Lean 4 as standalone Formal Papers packages built on Mathlib, TauCeti, cslib, cslib-frontier, and PaperLib.
---

# Formalize a Paper (`/formalize`)

Formalize a work end-to-end as a standalone, `sorry`-free Lean 4 package inside **`formal-papers-<period>`**. Follow [`AGENTS.md`](../../../AGENTS.md) and [`CONTRIBUTING.md`](../../../CONTRIBUTING.md).

## 1. Preflight & Package Setup

1. Route and scaffold the package from a `formal-papers` checkout into **`formal-papers-<period>`** (`[<yyyy>/]{arxiv/<id>,journals/<slug>,books/<slug>,other/<slug>}/`):
   ```bash
   python3 scripts/doctor.py check --arxiv <id>
   python3 scripts/new_work.py --arxiv <id> --out formal-papers-<period>
   ```
   (For non-arXiv works, pass `--slug`, `--year`, `--category`, and `--url`.)
2. Enter the scaffolded package, fetch precompiled caches (`lake exe cache get` — never build `Mathlib`, `TauCeti`, or `PaperLib` from scratch), and locate the fetched `PaperLib` package directory for scripts:
   ```bash
   lake exe cache get
   FP_DIR="$(for d in .lake/packages/PaperLib .lake/packages/FormalPapers .lake/packages/formal-papers; do [ -d "$d" ] && printf '%s\n' "$d" && break; done)"
   ```
3. Stage raw upstream manuscripts locally inside **gitignored `.source/`** only (`python3 "$FP_DIR/scripts/prepare_source.py" --arxiv <id> --out-dir .source`). **Never commit `.source/` or raw manuscript files.**

## 2. Read the Source & Reuse Upstream

1. Outline the compiled source before `\end{document}`:
   ```bash
   python3 "$FP_DIR/scripts/tex_outline.py" .source --out .lake/tex_map.md
   ```
2. Search upstream before defining new types or lemmas (`Mathlib`, `TauCeti`, `cslib`, `cslib-frontier`, and `PaperLib`):
   ```bash
   python3 "$FP_DIR/scripts/search_paper_lib.py" --repo-root "$FP_DIR" --carriers <Concept>
   python3 "$FP_DIR/scripts/search_paper_lib.py" --repo-root "$FP_DIR" --topics <Area>
   ```
   Inspect read-only modules without loading full proofs using `python3 "$FP_DIR/scripts/read_lean.py" <FileOrMod>`.
3. Keep all single-paper definitions and helpers inside `Papers/<mod_id>/` (`namespace Papers.<mod_id>`). Do not create umbrella `Papers/<mod_id>.lean` files or cross-paper imports. When adding reusable prerequisites to `PaperLib/`, follow the two-form airgap in `AGENTS.md` §3 (standalone textbook-general descriptions only, no source-paper content).

## 3. Formalize Faithfully

- Start every `.lean` file with `module`, minimal `public import`s (`import` for proof-only deps), and `public section` inside `namespace Papers.<mod_id>`.
- Match every definition and theorem statement 1-to-1 to the source (no invented regularity hypotheses, surrogate definitions, unguarded totalizations like `/ 0`, `Nat.sub`, real `sInf (sSup ...)` minimax `+∞ → 0` inversions, unguarded `gradient`/`fderiv`/`deriv = 0` KKT predicates, `1 / υ = 0` penalty drops, unguarded Bochner `∫ = 0`, or `klDiv` `/ 0` + `log 0` sign bugs, tautological deterministic stand-ins for probabilistic bounds, literal `P → P` open-conjecture wrappers, or `sorry`). Never substitute a simplified toy stand-in for a load-bearing component (cryptographic primitive, PDE/discretization operator, neural architecture, channel/noise model, or geometric structure) that breaks its essential security, soundness, physical, or mathematical invariant; either formalize the genuine component or parameterize over an abstract interface with explicit load-bearing hypotheses.
- Add a non-degenerate joint-hypothesis witness for headline theorems that introduce custom predicates or structures, prove a nonzero/non-constant witness for paper-local functional-equation or domain predicates AND custom numeric `def`s using totalized operations (`/` , `Nat.sub`, `sSup`/`sInf`, `deriv`, `sqrt`, `Real.log`) so totalizations cannot silently collapse them to `0`, and on constructive source proofs either keep the proof constructive (`@[constructive_zf]`) or explicitly disclose `Classical.choice` in `## Formalization Notes`. Never prove a failure or incompleteness claim by passing a vacuous input (`[]`, `∅`, `0`) or exploiting a junk value (`Real.log 0 = 0`, `Nat.divisors 0 = ∅`).
- Formalize computer-assisted, CAS, solver, interval-arithmetic, and finite-enumeration arguments (inspecting any staged `.source/code/` scripts or data locally, without ever committing `.source/` files) by certifying explicit exact mathematical witnesses (rational, algebraic, combinatorial, group-theoretic, dual/SOS/Nullstellensatz, or rigorous enclosure certificates) or proving the step directly in `Papers/<mod_id>/` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`/`Lean.ofReduceBool`).
- Open conjectures and unrefereed preprints must be explicit `: Prop` hypotheses (never `axiom` or `megatheorem`, and never literal `P → P` wrappers on flawed claimed proofs of open conjectures).
- If a source claim has a minor discrepancy or counterexample, prove a counterexample (formally verifying all implicit domain, regularity, and normalization qualifiers from the source prose, such as `IntegrableOn` and `∫ = 1` for a probability density, without relying on Mathlib junk values) and the sharp repair (or disproof) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), and document it collegially in `README.md` under `## Formalization Notes` (never in a separate refutation section).
- Keep the top-of-`README.md` source-version notice block (``> This formalization is of ...`` linking `formalization.yaml`) seeded by `scripts/new_work.py` (with the exact verified `vN` on arXiv works, or adapted for non-arXiv sources), include verified `arXiv:<id>vN` version tags matching the required `formalization.yaml` `sources[0].arxiv_version` (`v<N>`) and `.source/.arxiv_version` (never omit `arxiv_version` on an arXiv work and never guess `v1`/`v2` or copy unverified doc labels into `formalization.yaml`—always verify the exact staged revision via `--arxiv <id>v<N>` / `.source/.arxiv_version`), preserve original upstream `.tex` filenames in `.source/` and citations (do not rename single-file `.tex` sources to `main.tex`), and include section-to-Lean correspondence and required `CC BY*` / `CC0` attribution (`python3 "$FP_DIR/scripts/prepare_source.py" --offline --out-dir .source --print-attribution`). Paper-level `status.axioms` in `formalization.yaml` is machine-stamped from built `.olean`s by `python3 "$FP_DIR/scripts/pre_commit.py"` (never hand-guess `status.axioms` or add per-result `status.main_results[*].axioms`, and omit hand-authored axiom lists from `README.md`).

## 4. Verify Before Opening a PR

Run inside the standalone work package (scoped — never full-repo builds):

```bash
python3 "$FP_DIR/scripts/fix_lean_lint.py" --check Papers/<mod_id>
lake build --no-ansi -q
lake exe runLinter --no-build Papers.<mod_id>
lake exe module-system Papers.<mod_id>
lake exe axioms --root Papers
python3 "$FP_DIR/scripts/check_source_options.py" Papers/<mod_id>
python3 "$FP_DIR/scripts/formalization_yaml.py" validate formalization.yaml
python3 "$FP_DIR/scripts/doctor.py" check-pr --repo-dir <repo_dir> --arxiv <id>
```

Before pushing and opening your PR against `formal-papers-<period>`, inspect each elaborated declaration (`#check @decl`), unfolded definition body, and `#print axioms` footprint against the source manuscript.
