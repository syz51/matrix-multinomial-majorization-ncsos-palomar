# Noncommutative Matrix Multinomial Bounds, Zhang's Majorization Conjectures, and Exact Jordan-Split NC-SOS Inequalities (Palomar Registry Package)

[![CI](https://github.com/syz51/matrix-multinomial-majorization-ncsos-palomar/actions/workflows/ci.yml/badge.svg)](https://github.com/syz51/matrix-multinomial-majorization-ncsos-palomar/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864983.svg)](https://doi.org/10.5281/zenodo.24864983)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**[Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24864984)** · **[Full 50-Theorem Companion Repository (`v1.0.0`)](https://github.com/syz51/matrix-multinomial-majorization-ncsos)** · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository is a self-contained, Lean `v4.36.0` `module`-system formalization packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via [`https://submit.palomar-registry.org/`](https://submit.palomar-registry.org/). It exposes **five research-level raw-Mathlib flagship theorems** in [`Challenge.lean`](Challenge.lean) — with **zero custom definitions** in the statement surface — paired with zero-`sorry` proofs in [`Solution.lean`](Solution.lean) and [`MatrixInequalities/`](MatrixInequalities/).

## Advertised Flagship Theorems (`Challenge.lean`)

Every declaration in [`Challenge.lean`](Challenge.lean) imports **only** canonical Mathlib (`v4.36.0`) and states its hypotheses and conclusions directly in standard Mathlib primitives (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Real.sqrt`, `IsHermitian.eigenvalues₀`):

| # | Declaration (`MatrixInequalities.Headline.*`) | Mathematical Statement |
| :--- | :--- | :--- |
| 1 | `trinomial_eight_ninths` | Sharp all-dimension `8/9` ordered quartic trinomial lower bound for arbitrary PSD $`A, B, C`$ + exact $`2 \times 2`$ Mercedes-Benz qubit POVM attainment. |
| 2 | `multinomial4_thirteen_sixteenths` | Sharp all-dimension `13/16` ordered quartic 4-matrix multinomial lower bound for arbitrary PSD $`A, B, C, D`$ (via an exact 11-orbit, 33-norm integer NC-SOS identity) + exact $`2 \times 2`$ planar 4-gon POVM attainment. |
| 3 | `sextic_jordan_exact_c3star` | Exact sharp sextic Jordan-split NC-SOS constant $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ for $`\lVert (A + iB)^3 \rVert_F^2 \ge c_3^{\ast} \mathrm{Re}\,\mathrm{tr}(A^6)`$ over all PSD $`A`$ and Hermitian $`B`$, plus exact $`2 \times 2`$ attainment. |
| 4 | `octic_decic_and_dimension_drop` | All-dimension octic (`831/10000`) and decic (`69/10000`) NC-SOS lower bounds, unconstrained $`2 \times 2`$ lower bound (`> 877/10000`), and explicit $`3 \times 3`$ witness (`< 832/10000`) proving strict $`n = 3 < n = 2`$ dimension drop. |
| 5 | `zhang_conj55_d2_and_refutation` | Full $`2 \times 2`$ resolution of Zhang Conjecture 5.5: even degrees hold unconditionally, commuting Hermitian pairs satisfy $`R_k(A, B) = (A + B)^k`$ (equality in weak majorization at every degree regardless of trace sign), and for **noncommuting** $`2 \times 2`$ Hermitian pairs ($`A B \neq B A`$) at all odd degrees $`2n + 1 \ge 5`$, weak majorization holds iff $`\mathrm{Re}\,\mathrm{tr}(A + B) \ge 0`$. Also exhibits an explicit $`3 \times 3`$ strictly positive definite pair with simple-spectrum $`A + B = \mathrm{diag}(6, 299/50, 2)`$ ruling out the higher-degree ($`k = 5, 6`$) extension of Zhang's double-commutator-plus-sum-of-squares decomposition template (eq. 5.1). |

Supporting lemmas (including the nilpotent real-part barrier in [`MatrixInequalities/NilpotentBarrier.lean`](MatrixInequalities/NilpotentBarrier.lean)) remain in the proof library rather than in `Challenge.lean`.

For the complete LaTeX manuscript, 60-digit FLINT/SymPy cross-check suite, and all **50 comparator-checked theorems** (including the Schatten $`S_p`$ contraction parallelogram, Ky Fan Hermitian sandwich majorization, all-dimension exponential majorization chain, and the planar $`m`$-gon law for every $`m \ge 3`$), see the immutable `v1.0.0` companion repository [`syz51/matrix-multinomial-majorization-ncsos`](https://github.com/syz51/matrix-multinomial-majorization-ncsos) (`8bd5bff5ea2ad1089acafdf912a2865d53b5b172`, Zenodo Version DOI [`10.5281/zenodo.24864984`](https://doi.org/10.5281/zenodo.24864984)).

## Mathematical Context & Sources

- **Companion preprint:** Y. Sun, *Noncommutative Matrix Multinomial Bounds, Spectral Majorization, and Exact Jordan-Split Sum-of-Squares Inequalities*, Zenodo Preprint (`v1.0.0`, 5 December 2026), [`doi:10.5281/zenodo.24864984`](https://doi.org/10.5281/zenodo.24864984) (Concept DOI [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983)).
- **Background:** T. Zhang, *Weak majorization inequalities for the cubic and quartic coefficients of* $`e^{(A+B)t}`$ *versus* $`e^{At} e^{Bt}`$, *Linear Algebra Appl.* **755** (2027; online 2026), 42–57, [`doi:10.1016/j.laa.2026.10.036`](https://doi.org/10.1016/j.laa.2026.10.036) (`arXiv:2601.07286v1`).
- **Background:** R. Kumar and R. Meka, *A Non-Commutative Binomial Theorem, Extensions, and Applications*, [`arXiv:2611.33774v1`](https://arxiv.org/abs/2611.33774v1) [math.FA] (25 November 2026).

## Repository Map

- [`Challenge.lean`](Challenge.lean) — Human-auditable statement surface (5 research-level raw-Mathlib theorems, zero custom definitions, deliberate `by sorry`).
- [`Solution.lean`](Solution.lean) — Zero-`sorry` proofs matching [`Challenge.lean`](Challenge.lean) declaration-for-declaration.
- [`MatrixInequalities/`](MatrixInequalities/) — 20 pure-Mathlib `module`-system proof modules backing `Solution.lean`.
- [`comparator.json`](comparator.json) — Palomar Comparator configuration specifying all 5 compared declarations and standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- [`formalization.yaml`](formalization.yaml) — `v0.4` structured provenance, authorship, automation, fidelity, and alignment metadata.
- [`scripts/`](scripts/) — PalomarTemplate preflight scripts (`check-lean-sources.py`, `validate-formalization.rb`, `verify-comparator.sh`).
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) — Full PalomarTemplate CI (`licensee`, `validate-formalization.rb`, `check-lean-sources.py`, `lake build --wfail`, sandboxed `lake comparator` with `nanoda_bin` + `con-ron`) plus 5-kernel, 3-language verification (`leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, and `digama0/lean4lean --fresh Solution`).

## Local Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build --wfail MatrixInequalities Solution
lake env leanchecker Solution
./scripts/verify-comparator.sh   # requires Linux + bwrap
```

## Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every advertised theorem directly from standard Mathlib definitions across five independent Lean 4 kernels in three languages (Lean C++ kernel, Rust `nanoda_bin`, Rust `con-ron`, Lean `con-leche`, and Lean `digama0/lean4lean`).
