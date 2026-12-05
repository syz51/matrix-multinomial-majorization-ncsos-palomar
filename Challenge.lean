module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

public section

/-!
# Noncommutative Matrix Multinomial Bounds, Zhang's Majorization Conjectures, and Exact Jordan-Split NC-SOS Inequalities (`Challenge.lean`)

Six self-contained flagship theorems stated **directly in raw Mathlib primitives**
(`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Real.sqrt`,
`IsHermitian.eigenvalues₀`) with **zero custom definitions** in the statement surface.

These six theorems represent the headline raw-Mathlib results from:
- Y. Sun, *Noncommutative Matrix Multinomial Bounds, Spectral Majorization, and Exact
  Jordan-Split Sum-of-Squares Inequalities*, Zenodo Preprint (2026),
  `doi:10.5281/zenodo.24864984` (Concept DOI `10.5281/zenodo.24864983`),
building on R. Kumar and R. Meka (`arXiv:2611.33774v1`, Nov 2026) and
T. Zhang (*Linear Algebra Appl.* **755**, 2027, online 2026, 42–57, `doi:10.1016/j.laa.2026.10.036`,
`arXiv:2601.07286v1`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities.Headline

/-- **Theorem 1 (Sharp `8/9` Noncommutative Matrix Trinomial Bound & Attainment):**
(i) For every finite dimension `n` and every triple of complex PSD matrices `A, B, C : Matrix n n ℂ`,
`(8/9) Re tr((A + B + C)⁴) ≤ ∑_{a+b+c=4} C(4; a, b, c) Re tr(A^a B^b C^c)`.
(ii) The constant `8/9` is sharp: there exist `2 × 2` complex PSD matrices `A, B, C`
(the Mercedes-Benz qubit POVM) with `A + B + C = I₂`, `Re tr((A + B + C)⁴) = 2`,
and ordered trinomial sum `16/9 = (8/9) · 2`. -/
theorem trinomial_eight_ninths :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef →
      (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
        ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
        + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re) ∧
    (∃ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
      A + B + C = 1 ∧
      (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re = 2 ∧
      ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
        + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re =
        16 / 9) := by
  sorry

/-- **Theorem 2 (Sharp `13/16` Four-Matrix Ordered Quartic Multinomial Bound & Attainment):**
(i) For every finite dimension `n` and every quadruple of complex PSD matrices `A, B, C, D : Matrix n n ℂ`,
`(13/16) Re tr((A + B + C + D)⁴) ≤ ∑_{a+b+c+d=4} C(4; a, b, c, d) Re tr(A^a B^b C^c D^d)`.
(ii) The constant `13/16` is sharp: there exist `2 × 2` complex PSD matrices `A, B, C, D`
(the planar 4-gon POVM) with `A + B + C + D = 2 · I₂`, `Re tr((A + B + C + D)⁴) = 32`,
and ordered quartic multinomial sum `26 = (13/16) · 32`. -/
theorem multinomial4_thirteen_sixteenths :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B C D : Matrix n n ℂ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef → D.PosSemidef →
      let S := A + B + C + D
      (13 / 16 : ℝ) * ((S * S * S * S).trace).re ≤
        ((A * A * A * A).trace).re + ((B * B * B * B).trace).re +
          ((C * C * C * C).trace).re + ((D * D * D * D).trace).re
        + 4 * ((A * A * A * B).trace).re + 6 * ((A * A * B * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 6 * ((A * A * C * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((A * A * A * D).trace).re + 6 * ((A * A * D * D).trace).re + 4 * ((A * D * D * D).trace).re
        + 4 * ((B * B * B * C).trace).re + 6 * ((B * B * C * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 4 * ((B * B * B * D).trace).re + 6 * ((B * B * D * D).trace).re + 4 * ((B * D * D * D).trace).re
        + 4 * ((C * C * C * D).trace).re + 6 * ((C * C * D * D).trace).re + 4 * ((C * D * D * D).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re
        + 12 * ((A * A * B * D).trace).re + 12 * ((A * B * B * D).trace).re + 12 * ((A * B * D * D).trace).re
        + 12 * ((A * A * C * D).trace).re + 12 * ((A * C * C * D).trace).re + 12 * ((A * C * D * D).trace).re
        + 12 * ((B * B * C * D).trace).re + 12 * ((B * C * C * D).trace).re + 12 * ((B * C * D * D).trace).re
        + 24 * ((A * B * C * D).trace).re) ∧
    (∃ (A B C D : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ D.PosSemidef ∧
      let S := A + B + C + D
      S = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((S * S * S * S).trace).re = 32 ∧
      ((A * A * A * A).trace).re + ((B * B * B * B).trace).re +
          ((C * C * C * C).trace).re + ((D * D * D * D).trace).re
        + 4 * ((A * A * A * B).trace).re + 6 * ((A * A * B * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 6 * ((A * A * C * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((A * A * A * D).trace).re + 6 * ((A * A * D * D).trace).re + 4 * ((A * D * D * D).trace).re
        + 4 * ((B * B * B * C).trace).re + 6 * ((B * B * C * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 4 * ((B * B * B * D).trace).re + 6 * ((B * B * D * D).trace).re + 4 * ((B * D * D * D).trace).re
        + 4 * ((C * C * C * D).trace).re + 6 * ((C * C * D * D).trace).re + 4 * ((C * D * D * D).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re
        + 12 * ((A * A * B * D).trace).re + 12 * ((A * B * B * D).trace).re + 12 * ((A * B * D * D).trace).re
        + 12 * ((A * A * C * D).trace).re + 12 * ((A * C * C * D).trace).re + 12 * ((A * C * D * D).trace).re
        + 12 * ((B * B * C * D).trace).re + 12 * ((B * C * C * D).trace).re + 12 * ((B * C * D * D).trace).re
        + 24 * ((A * B * C * D).trace).re = 26) := by
  sorry

/-- **Theorem 3 (Exact Sharp Sextic Jordan-Split NC-SOS Constant `c₃* = (73 - 13√13)/54`):**
For every finite dimension `n`, every PSD matrix `A : Matrix n n ℂ`, and every Hermitian matrix
`B : Matrix n n ℂ`, `((73 - 13√13)/54) Re tr(A⁶) ≤ Re tr(((A + iB)³)ᴴ (A + iB)³)`, with exact
attainment on `2 × 2` (`A ≠ 0`). -/
theorem sextic_jordan_exact_c3star :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let A3 := A * A * A
      let V := A + Complex.I • B
      ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤
        (((V * V * V)ᴴ * (V * V * V)).trace).re) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧ A ≠ 0 ∧
      let A3 := A * A * A
      let V := A + Complex.I • B
      (((V * V * V)ᴴ * (V * V * V)).trace).re =
        ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re) := by
  sorry

/-- **Theorem 4 (All-Dimension Octic `831/10000` & Decic `69/10000` NC-SOS Bounds + Unconstrained `n = 3 < n = 2` Separation):**
(i) For every `n`, every PSD `A : Matrix n n ℂ`, and every Hermitian `B : Matrix n n ℂ`:
`(831/10000) Re tr(A⁸) ≤ ‖(A + iB)⁴‖_F²` and `(69/10000) Re tr(A¹⁰) ≤ ‖(A + iB)⁵‖_F²`.
(ii) Unconstrained dimension drop at `r = 4`: every nonzero `2 × 2` PSD `A` and arbitrary `2 × 2`
Hermitian `B` satisfy `(877/10000) Re tr(A⁸) < ‖(A + iB)⁴‖_F²`, whereas an explicit `3 × 3`
PSD/Hermitian pair achieves `‖(A + iB)⁴‖_F² < (832/10000) Re tr(A⁸)`. -/
theorem octic_decic_and_dimension_drop :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let V := A + Complex.I • B
      let A2 := A * A
      let A4 := A2 * A2
      let A5 := A4 * A
      (831 / 10000 : ℝ) * ((A4 * A4).trace).re ≤
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re ∧
      (69 / 10000 : ℝ) * ((A5 * A5).trace).re ≤
        ((((V * V) * (V * V) * V)ᴴ * ((V * V) * (V * V) * V)).trace).re) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ},
      A.PosSemidef → A ≠ 0 → B.IsHermitian →
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      (877 / 10000 : ℝ) * ((A4 * A4).trace).re <
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re <
        (832 / 10000 : ℝ) * ((A4 * A4).trace).re) := by
  sorry

/-- **Theorem 5 (All-Order Nilpotent Real-Part Barrier & Sharpness):**
For every `r ≥ 1` and every `n × n` nilpotent matrix `U^r = 0` with `I + U + Uᴴ ≥ 0`,
we have `I + U + Uᴴ ≤ r · I`, and the constant `r` is attained for every `r ≥ 1`. -/
theorem nilpotent_real_part_barrier :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {U : Matrix n n ℂ},
      U ^ r = 0 → (1 + U + Uᴴ).PosSemidef →
      ((r : ℂ) • (1 : Matrix n n ℂ) - (1 + U + Uᴴ)).PosSemidef) ∧
    (∀ (r : ℕ), 1 ≤ r →
      ∃ U : Matrix (Fin r) (Fin r) ℂ,
        U ^ r = 0 ∧ (1 + U + Uᴴ).PosSemidef ∧
        (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) = (r : ℂ) • (fun _ : Fin r => (1 : ℂ))) := by
  sorry

/-- **Theorem 6 (Full `d = 2` Resolution of Zhang Conj. 5.5 & `3 × 3` SPD Refutation of Zhang Prop. 5.1 / Thm. 5.3):**
(i) On `2 × 2` Hermitian matrices, `(A + B)^{2n} ≺_w R_{2n}(A, B)` unconditionally for all `n`,
and for non-commuting `A, B` and all odd `2n + 1 ≥ 5`, `(A + B)^{2n+1} ≺_w R_{2n+1}(A, B) ↔ Re tr(A + B) ≥ 0`.
(ii) On `3 × 3` strictly positive definite matrices, there exist explicit `A, B > 0` with simple-spectrum
`A + B = diag(6, 299/50, 2)` for which `R_k(A, B) - (A + B)^k` (`k = 5, 6`) admits NO commutator-plus-SOS
decomposition of Zhang (*Linear Algebra Appl.* **755**, 2027; online 2026) eq. (5.1). -/
theorem zhang_conj55_d2_and_refutation :
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian → ∀ (n : ℕ),
      let R2n : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1),
          ((Nat.choose (2 * n) p : ℕ) : ℂ) • (A ^ p * B ^ (2 * n - p) + B ^ (2 * n - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian) (hR : R2n.IsHermitian),
      hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian →
      A * B ≠ B * A → ∀ (n : ℕ), 2 ≤ n →
      let R2n1 : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1 + 1),
          ((Nat.choose (2 * n + 1) p : ℕ) : ℂ) •
            (A ^ p * B ^ (2 * n + 1 - p) + B ^ (2 * n + 1 - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian) (hR : R2n1.IsHermitian),
      (hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ↔
        0 ≤ ((A + B).trace).re) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosDef ∧ B.PosDef ∧
      A + B = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      ∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
        (f : Fin m → ℝ → ℝ) (_hf : ∀ j, Monotone (f j))
        (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
        let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
        let R5 : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 / 2 : ℂ) • ∑ p ∈ Finset.range (5 + 1),
            ((Nat.choose 5 p : ℕ) : ℂ) • (A ^ p * B ^ (5 - p) + B ^ (5 - p) * A ^ p)
        let R6 : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 / 2 : ℂ) • ∑ p ∈ Finset.range (6 + 1),
            ((Nat.choose 6 p : ℕ) : ℂ) • (A ^ p * B ^ (6 - p) + B ^ (6 - p) * A ^ p)
        let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
          (∑ j : Fin m, (c j : ℂ) •
            let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
              Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
            (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
          + ∑ q : Fin l, (W q)ᴴ * W q
        decomp ≠ R5 - (A + B) ^ 5 ∧
        decomp ≠ R6 - (A + B) ^ 6) := by
  sorry

end MatrixInequalities.Headline
