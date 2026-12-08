# Formal Papers & PaperLib — Agent & Workspace Guidelines

Canonical Lean 4 workspace guidelines for `formal-papers` (the shared **PaperLib** library) and `formal-papers-<period>` (time-sharded standalone works). Always write **"standard Lean axioms"** (`propext`, `Classical.choice`, `Quot.sound`) in prose and docs.

For the full contribution and PR workflow (including fork/routing/scaffold steps for cold-start agents), read [`CONTRIBUTING.md`](CONTRIBUTING.md).

## 1. Repository Stack

1. **Upstream libraries** (never duplicate): `Mathlib`, `TauCeti`, `cslib`, and `cslib-frontier`. Reuse `CslibFrontier.Tactic.*` via private `import`s (`polytime` via `PaperLib.Computability.Complexity.PolynomialTime.CslibBridge`, `ennreal_to_real`, `cast_linarith`/`cast_nlinarith`, `update_simp`, `finset_card`, `fin_index`, `pmf_swap`/`pmf_hoist`, `fo_qf`/`fo_reduction`) instead of hand-rolling local combinator boilerplate.
2. **`PaperLib`** (`PaperLib/<Area>/<Subarea>/<Module>.lean`, `import PaperLib.*`): Textbook-general, source-agnostic, universe-polymorphic modules under canonical areas (`scripts/canonical_l2_taxonomy.json`). Keep `PaperLib.lean` empty (`globs = ["PaperLib.*"]`), import concrete leaves directly (no umbrella `.lean` files), and maintain 1-to-1 bibliographic annotations in `annotations/PaperLib/.../<Module>.jsonl`.
3. **`formal-papers-<period>`** (`[<yyyy>/]{arxiv/<id>,journals/<slug>,books/<slug>,other/<slug>}/`): Standalone per-work Lake packages with `Papers/<mod_id>/*.lean` (no umbrella `.lean`), `formalization.yaml` (`v0.4`), and `README.md`. Keep raw upstream manuscripts in gitignored `.source/`—never commit them.

## 2. Search Before Defining

Use `python3 scripts/search_paper_lib.py` (never `find` or `grep -rn` over `.lake/packages/`):

- `--suggest-module "<concept>"` — pick canonical `<Area>/<Subarea>/` placement and find sibling leaves.
- `--carriers <Name ...>` / `<query ...>` — search canonical carriers and declarations across `Mathlib`, `TauCeti`, `cslib`, `cslib-frontier`, and `PaperLib`.
- `--topics <Area>` / `--module <Mod>` — list subareas or inspect a module's public API and transitive `megatheorem`s.
- `--doi <ref>` / `--bib <file>` / `--conjectures` — search bibliographic annotations and open-conjecture `Prop` predicates.
- `--check-file <Mod.lean>` / `--check-l2 <Mod.lean>` / `--revdeps <Mod>` — check FQN collisions, L2 placement, and reverse dependencies.

When reading upstream `Mathlib`/`TauCeti`/`cslib`/`cslib-frontier`/`PaperLib` files or read-only `Papers/` modules, **prefer `python3 scripts/read_lean.py <FileOrMod[:START-END[,...]]>... [--decl <Pat>]`** over `view_file` (batch multiple files, directories, or comma-separated line windows in one call, e.g. `read_lean.py A.lean:1-120 B.lean:1-80,400-520`): it omits multi-line `theorem`/`lemma` proof bodies while preserving all `def`/`structure`/`class`/`instance`/`megatheorem` bodies, docstrings, active `namespace`/`open`/`variable` scope headers, and exact 1-indexed line numbers (clamped by compiled `.ilean` ranges when fresh, auto-capped to fit shell output cleanly). Pass `--with-proofs -L START-END` (or use `view_file`) only on files you are editing or when inspecting a specific proof.

## 3. PaperLib Bar & Airgap

- **Extend before adding**: Modifying, extending, and consolidating existing `PaperLib/` modules (with matching `.jsonl` updates and `scripts/reverse_cone_ci.py` verification) is preferred over creating fragmented sibling leaves.
- **Two-form airgap**: When requesting or authoring `PaperLib/` work, pass **only** (1) a well-known theorem/construction name (+ optional published citation) or (2) a standalone textbook-general mathematical description. Never pass source-paper files, `.source/`, slugs, call-site Lean snippets, or proof-specific constants into `PaperLib/`. Keep all paper-specific glue, bundles, witnesses, and helpers in `Papers/<mod_id>/`.
- **Forbidden in `PaperLib/`**: Raw `axiom` declarations, paper/workflow scaffolding (`Skeleton.lean`, `PureCarrier.lean`, `*Dag/`, `*Elim/`, `Pillar[0-9]*/`, `subgoal_*`, `Sec*`, `*Witness`), and non-Apache-2.0 contributions.

## 4. Namespaces, Encapsulation & Hygiene

- **Namespaces**: Wrap 100% of `PaperLib/` public declarations in `namespace PaperLib`, and 100% of work declarations in `namespace Papers.<mod_id>`.
- **Encapsulation**: Use plain `public section` (no blanket `@[expose] public section`; use per-declaration `@[expose]` only when kernel reduction is needed) and private `import` for proof-only dependencies.
- **Global hygiene**: No unscoped `notation`/`attribute [-instance]`, root `export`, orphan global instances on upstream types, `priority := high` global instances, `@[simp]` on `class` iffs or multi-conjunct `*_iff`, subtype-of-tuple structure dodges, leftover `#print`/`#check`/`#eval`, or unallowlisted `@[nolint]`.

## 5. Mathematical Fidelity, Axioms & Source Errors

- **`sorry`-free, standard Lean axioms**: Every declaration compiles `sorry`-free and `0` warnings under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), checked by `lake exe axioms` (which allows only those plus private `<thm>.megatheoremAx` axioms owned by a non-`Meta` `PaperLib.*` module and kernel-matched to `@[megatheorem]`, and rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, raw/unpaired `axiom` declarations, duplicate declaration names, and `PaperLib.*` transitive `megatheorem` dependents missing `@[megatheorem_corollary]`). `Papers.*` may depend on `PaperLib` `megatheorem`s directly; paper-level `status.axioms` in `formalization.yaml` (`v0.4`) is machine-stamped and parity-checked from built `.olean`s by `python3 scripts/pre_commit.py` (never hand-guess or strip a valid stamped `status.axioms`, omit per-result `status.main_results[*].axioms`, and omit hand-authored axiom lists from `README.md`). Match theorem binders 1-to-1 to compiled `.tex` statements (no smuggled lemmas, invented regularity hypotheses, surrogate/by-fiat carriers, or narrowed domains).
- **Published `megatheorem`s vs. conjectures**: Deep cited peer-reviewed published theorems (journal, monograph, refereed conference) may be stated as atomic (`< 8` conjuncts) `megatheorem`s in `PaperLib/` (never axiomatize the target paper's own results, few-module textbook proofs, consequences of an existing `PaperLib` `megatheorem`—add those to `PaperLib/` across the two-form airgap with a proof tagged `@[megatheorem_corollary]` instead, which may be refactored later—open conjectures, or `arXiv`-only preprints). Open conjectures and unrefereed preprints must be explicit `Prop` hypotheses.
- **Non-vacuity & totalizations**: Provide unconditional non-degenerate joint-hypothesis witnesses for headline theorems with custom predicates/structures (private or `example` in `PaperLib/`), and guard Mathlib totalizations (`/ 0`, `ℕ` subtraction, `Real.log`/`sqrt`, `∫`, `tsum`, `deriv`, `natDegree`, `finrank`).
- **Source discrepancies**: Document minor repairs (with a counterexample and sharp fix) or disproved claims (under standard Lean axioms, retaining all standing hypotheses) collegially in `README.md ## Formalization Notes`.
- **Licensing & attribution**: Eligibility applies only to the paper's mathematics (not bundled `.cls`/`.sty` macros). Include required `CC-BY*` / `CC0` attribution in `README.md ## Source & Attribution` and `Papers/<mod_id>/**/*.lean` headers.

## 6. Editing Limits & Verification

- **Formatting & protected paths**: Keep non-`import` lines `≤ 100` columns and modules within `style.longFile = 1500`. Do not edit `.source/`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.lake/packages/**`, `PaperLib.lean`, `PaperLib/Meta/**`, or `scripts/*.py` during paper runs.
- **Pre-commit gates**: Run `python3 scripts/pre_commit.py` (or scoped `lake build`, `lake exe runLinter --no-build <Mod...>`, `lake exe module-system <Mod...>`, `lake exe axioms --module <Mod>`, `check_source_options.py`, `check_annotations.py`, and `reverse_cone_ci.py`; inside a standalone work package where `PaperLib` is linked at `.lake/packages/PaperLib`, invoke hub scripts as `python3 .lake/packages/PaperLib/scripts/<script>.py`).

## Skills

- **`.agents/skills/formalize/SKILL.md`**: end-to-end paper formalization workflow.
