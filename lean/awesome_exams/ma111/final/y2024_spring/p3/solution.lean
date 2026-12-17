module

public import awesome_exams.ma111.final.y2024_spring.p3.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p3

public section

/-!
# 2024 春 高等代数 II 期末 第 3 题：解答

对全部 $2 \times 2$ 矩阵按合同关系 $A \sim B \iff \exists S,\ \det S \ne 0,\ B = S^{\mathsf T} A S$
分类：将 $A$ 唯一分解为对称部分 `symPart A` 与斜对称部分 `skewCoeff A • skewJ`，合同变换满足
- `symPart (Pᵀ * A * P) = Pᵀ * symPart A * P`；
- `skewCoeff (Pᵀ * A * P) = P.det * skewCoeff A`。

由此分三种合同不变的情形：
1. `skewCoeff A = 0`（$A$ 对称）：对角化并归一化到 $\mathbb{C}$ 上 3 类 / $\mathbb{R}$ 上 6 类；
2. `skewCoeff A ≠ 0` 且 `symPart A = 0`：用 $\operatorname{diag}(c^{-1}, 1)$ 化为 `skewJ`；
3. `skewCoeff A ≠ 0` 且 `symPart A ≠ 0`：先归一 `skewCoeff` 为 `1`，再用 $\operatorname{SL}_2$
   合同化简对称部分为对角形，得到 $\mathbb{C}$ 上的 `nonSymRepPos ℂ ρ`（$\rho \in \mathbb{C}$）
   及 $\mathbb{R}$ 上的 `nonSymRepPos ℝ ρ`（$\rho \in \mathbb{R}$）与
   `nonSymRepNeg ℝ ρ`（$\rho \ge 0$）。

唯一性由以下合同不变量直接区分：`skewCoeff = 0` 与否、`symPart = 0` 与否、
对称分支上的行列式零性与二次型正负值、非对称分支归一 `skewCoeff = 1` 后
`symPart` 的正值存在性与行列式 `(symPart B).det = ρ`。
-/

/-! ### 合同等价关系与基本不变量 -/

private lemma cong_refl {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    Congruent A A := by
  refine ⟨1, ?_, ?_⟩ <;> simp

private lemma cong_symm_aux {K : Type} [Field K] (S : Matrix (Fin 2) (Fin 2) K)
    (hS : IsUnit S.det) (A : Matrix (Fin 2) (Fin 2) K) :
    A = (S⁻¹)ᵀ * (Sᵀ * A * S) * S⁻¹ := by
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  calc A = 1ᵀ * A * 1 := by simp
    _ = (S * S⁻¹)ᵀ * A * (S * S⁻¹) := by rw [hSS]
    _ = ((S⁻¹)ᵀ * Sᵀ) * A * (S * S⁻¹) := by rw [Matrix.transpose_mul]
    _ = (S⁻¹)ᵀ * (Sᵀ * A * S) * S⁻¹ := by simp [Matrix.mul_assoc]

private lemma cong_symm {K : Type} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : Congruent A B) : Congruent B A := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S⁻¹, Matrix.isUnit_nonsing_inv_det S hS, cong_symm_aux S hS A⟩

private lemma cong_trans {K : Type} [Field K] {A B C : Matrix (Fin 2) (Fin 2) K}
    (hAB : Congruent A B) (hBC : Congruent B C) : Congruent A C := by
  obtain ⟨S, hS, rfl⟩ := hAB
  obtain ⟨T, hT, rfl⟩ := hBC
  refine ⟨S * T, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hS.mul hT
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma cong_zero_iff {K : Type} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : Congruent A B) : A = 0 ↔ B = 0 := by
  obtain ⟨S, hS, rfl⟩ := h
  constructor
  · intro hA
    rw [hA]
    simp
  · intro hB
    rw [cong_symm_aux S hS A, hB]
    simp

private def q {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) : K :=
  v ⬝ᵥ (A *ᵥ v)

private lemma q_smul {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (s : K) (v : Fin 2 → K) :
    q A (s • v) = s ^ 2 * q A v := by
  simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma q_diag2 {K : Type} [Field K] (a b : K) (v : Fin 2 → K) :
    q (diag2 K a b) v = a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
  simp [q, diag2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma cong_q_eq {K : Type} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : Congruent A B) :
    ∃ S : Matrix (Fin 2) (Fin 2) K, IsUnit S.det ∧ B = Sᵀ * A * S ∧
      ∀ v : Fin 2 → K, q B v = q A (S *ᵥ v) := by
  obtain ⟨S, hS, hB⟩ := h
  refine ⟨S, hS, hB, ?_⟩
  intro v
  simp only [q, hB]
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private lemma cong_q_exists_iff {K : Type} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : Congruent A B) (P : K → Prop) :
    (∃ v : Fin 2 → K, P (q A v)) ↔ (∃ v : Fin 2 → K, P (q B v)) := by
  obtain ⟨S, hS, hB, hq⟩ := cong_q_eq h
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨S⁻¹ *ᵥ v, ?_⟩
    have hmul : S *ᵥ (S⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS]
      simp
    rw [hq, hmul]
    exact hv
  · rintro ⟨v, hv⟩
    refine ⟨S *ᵥ v, ?_⟩
    rw [← hq]
    exact hv

private lemma cong_det_zero_iff {K : Type} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : Congruent A B) : A.det = 0 ↔ B.det = 0 := by
  obtain ⟨S, hS, hB⟩ := h
  have hSne : S.det ≠ 0 := hS.ne_zero
  have hdet : B.det = S.det * S.det * A.det := by
    rw [hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hSS : S.det * S.det ≠ 0 := mul_ne_zero hSne hSne
  rw [hdet, mul_eq_zero]
  constructor
  · intro hA
    exact Or.inr hA
  · rintro (h' | h')
    · exact absurd h' hSS
    · exact h'

/-! ### 对称与斜对称分解及其合同变换规律 -/

private def symPart {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![A 0 0, (A 0 1 + A 1 0) / 2; (A 0 1 + A 1 0) / 2, A 1 1]

private def skewCoeff {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) : K :=
  (A 0 1 - A 1 0) / 2

private lemma symPart_isSymm {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    (symPart A).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart]

private lemma eq_of_symPart_skewCoeff {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) :
    A = !![(symPart A) 0 0, (symPart A) 0 1 + skewCoeff A;
           (symPart A) 0 1 - skewCoeff A, (symPart A) 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart, skewCoeff] <;> field_simp [h2] <;> ring

private lemma isSymm_of_skewCoeff_eq_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (h : skewCoeff A = 0) : A.IsSymm := by
  have hsub : A 0 1 - A 1 0 = 0 := by
    unfold skewCoeff at h
    exact (div_eq_zero_iff.mp h).resolve_right h2
  have h01 : A 0 1 = A 1 0 := sub_eq_zero.mp hsub
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01]

private lemma symPart_congr {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (P A : Matrix (Fin 2) (Fin 2) K) :
    symPart (Pᵀ * A * P) = Pᵀ * symPart A * P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symPart, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring

private lemma skewCoeff_congr {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (P A : Matrix (Fin 2) (Fin 2) K) :
    skewCoeff (Pᵀ * A * P) = P.det * skewCoeff A := by
  simp [skewCoeff, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  field_simp [h2]
  ring

private lemma cong_symPart {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) K} (h : Congruent A B) :
    Congruent (symPart A) (symPart B) := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S, hS, symPart_congr h2 S A⟩

private lemma cong_skewCoeff_zero_iff {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) K} (h : Congruent A B) :
    skewCoeff A = 0 ↔ skewCoeff B = 0 := by
  obtain ⟨S, hS, rfl⟩ := h
  rw [skewCoeff_congr h2 S A, mul_eq_zero]
  exact ⟨fun hA => Or.inr hA, fun h' => h'.resolve_left hS.ne_zero⟩

private lemma cong_symPart_det_eq_of_skewCoeff_one {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) K} (h : Congruent A B)
    (hA : skewCoeff A = 1) (hB : skewCoeff B = 1) :
    (symPart A).det = (symPart B).det := by
  obtain ⟨S, _, rfl⟩ := h
  have hSdet : S.det = 1 := by
    rw [skewCoeff_congr h2 S A, hA, mul_one] at hB
    exact hB
  rw [symPart_congr h2 S A, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hSdet]
  ring

private lemma skewCoeff_zero_mat {K : Type} [Field K] :
    skewCoeff (0 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  simp [skewCoeff]

private lemma skewCoeff_diag2 {K : Type} [Field K] (a b : K) :
    skewCoeff (diag2 K a b) = 0 := by
  simp [skewCoeff, diag2]

private lemma skewCoeff_skewJ {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    skewCoeff (skewJ K) = 1 := by
  simp [skewCoeff, skewJ]
  field_simp [h2]
  ring

private lemma symPart_skewJ {K : Type} [Field K] :
    symPart (skewJ K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart, skewJ]

private lemma skewCoeff_nonSymRepPos {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (ρ : K) :
    skewCoeff (nonSymRepPos K ρ) = 1 := by
  simp [skewCoeff, nonSymRepPos]
  field_simp [h2]
  ring

private lemma symPart_nonSymRepPos {K : Type} [Field K] (ρ : K) :
    symPart (nonSymRepPos K ρ) = diag2 K 1 ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart, nonSymRepPos, diag2]

private lemma skewCoeff_nonSymRepNeg {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (ρ : K) :
    skewCoeff (nonSymRepNeg K ρ) = 1 := by
  simp [skewCoeff, nonSymRepNeg]
  field_simp [h2]
  ring

private lemma symPart_nonSymRepNeg {K : Type} [Field K] (ρ : K) :
    symPart (nonSymRepNeg K ρ) = diag2 K (-1) (-ρ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart, nonSymRepNeg, diag2]

/-! ### 对称情形的对角化与归一化 -/

private lemma diag2_swap_eq {K : Type} [Field K] (a b : K) :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)ᵀ * diag2 K a b * !![0, 1; 1, 0] =
      diag2 K b a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diag2_swap_congr {K : Type} [Field K] (a b : K) :
    Congruent (diag2 K a b) (diag2 K b a) := by
  refine ⟨!![0, 1; 1, 0], ?_, (diag2_swap_eq a b).symm⟩
  have hdet : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
    simp [Matrix.det_fin_two]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)

private lemma diag2_scale_eq {K : Type} [Field K] (a b s t : K) :
    (diag2 K s t)ᵀ * diag2 K a b * diag2 K s t = diag2 K (a * s ^ 2) (b * t ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma diag2_scale_congr {K : Type} [Field K] (a b s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    Congruent (diag2 K a b) (diag2 K (a * s ^ 2) (b * t ^ 2)) := by
  refine ⟨diag2 K s t, ?_, (diag2_scale_eq a b s t).symm⟩
  have hdet : (diag2 K s t).det = s * t := by simp [diag2, Matrix.det_fin_two]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hs ht)

private lemma diagonalize_a_ne_zero {K : Type} [Field K] (a b c : K) (ha : a ≠ 0) :
    ∃ u v : K, Congruent (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) K) (diag2 K u v) := by
  refine ⟨a, c - b ^ 2 / a, ?_⟩
  refine ⟨!![1, -b / a; 0, 1], ?_, ?_⟩
  · have hdet : (!![1, -b / a; 0, 1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [ha]; ring

private lemma diagonalize_a_zero_c_ne_zero {K : Type} [Field K] (b c : K) (hc : c ≠ 0) :
    ∃ u v : K, Congruent (!![0, b; b, c] : Matrix (Fin 2) (Fin 2) K) (diag2 K u v) := by
  refine ⟨c, -b ^ 2 / c, ?_⟩
  refine ⟨!![0, 1; 1, -b / c], ?_, ?_⟩
  · have hdet : (!![0, 1; 1, -b / c] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hc]; ring

private lemma diagonalize_case3 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (b : K) :
    Congruent (!![0, b; b, 0] : Matrix (Fin 2) (Fin 2) K) (diag2 K (2 * b) (-(2 * b))) := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · have hdet : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K).det = -2 := by
      simp [Matrix.det_fin_two]; ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by simpa using neg_ne_zero.mpr h2)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma symm_diagonalizable {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.IsSymm) :
    ∃ u v : K, Congruent A (diag2 K u v) := by
  have hA10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hA 0) 1
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using this
  have hAeq : A = !![A 0 0, A 0 1; A 0 1, A 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA10]
  by_cases ha : A 0 0 = 0
  · by_cases hc : A 1 1 = 0
    · by_cases hb : A 0 1 = 0
      · refine ⟨0, 0, ?_⟩
        have hA0 : A = 0 := by
          rw [hAeq]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]
        rw [hA0]
        have hd : diag2 K 0 0 = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
        rw [hd]
        exact cong_refl 0
      · have h := diagonalize_case3 h2 (A 0 1)
        refine ⟨2 * A 0 1, -(2 * A 0 1), ?_⟩
        have hmat : (!![0, A 0 1; A 0 1, 0] : Matrix (Fin 2) (Fin 2) K) = A := by
          rw [hAeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc]
        rw [hmat] at h
        exact h
    · obtain ⟨u, v, h⟩ := diagonalize_a_zero_c_ne_zero (A 0 1) (A 1 1) hc
      refine ⟨u, v, ?_⟩
      have hmat : (!![0, A 0 1; A 0 1, A 1 1] : Matrix (Fin 2) (Fin 2) K) = A := by
        rw [hAeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha]
      rw [hmat] at h
      exact h
  · obtain ⟨u, v, h⟩ := diagonalize_a_ne_zero (A 0 0) (A 0 1) (A 1 1) ha
    refine ⟨u, v, ?_⟩
    have hmat : (!![A 0 0, A 0 1; A 0 1, A 1 1] : Matrix (Fin 2) (Fin 2) K) = A := hAeq.symm
    rw [hmat] at h
    exact h

private lemma diag2_zero {K : Type} [Field K] : diag2 K 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2]

private lemma sqrt_ne_zero_of_pos {a : ℝ} (ha : 0 < a) : Real.sqrt a ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr ha)

private lemma real_scale_pos {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, s ≠ 0 ∧ a * s ^ 2 = 1 := by
  refine ⟨(Real.sqrt a)⁻¹, inv_ne_zero (sqrt_ne_zero_of_pos ha), ?_⟩
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hne : Real.sqrt a ≠ 0 := sqrt_ne_zero_of_pos ha
  calc a * (Real.sqrt a)⁻¹ ^ 2 = (Real.sqrt a) ^ 2 * ((Real.sqrt a)⁻¹) ^ 2 := by rw [hsq]
    _ = (Real.sqrt a * (Real.sqrt a)⁻¹) ^ 2 := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hne, one_pow]

private lemma real_scale_neg {a : ℝ} (ha : a < 0) :
    ∃ s : ℝ, s ≠ 0 ∧ a * s ^ 2 = -1 := by
  obtain ⟨s, hs, hval⟩ := real_scale_pos (neg_pos.mpr ha : 0 < -a)
  refine ⟨s, hs, ?_⟩
  have h := congrArg Neg.neg hval
  simpa using h

private lemma diag2_congr_C_one_zero (u : ℂ) (hu : u ≠ 0) :
    Congruent (diag2 ℂ u 0) (diag2 ℂ 1 0) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u⁻¹ : ℂ) (by norm_num : 0 < 2)
  have hsu : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
    exact hu hs.symm
  have hval : u * s ^ 2 = 1 := by
    rw [hs, mul_inv_cancel₀ hu]
  have hstep := diag2_scale_congr (K := ℂ) u 0 s 1 hsu one_ne_zero
  have heq : diag2 ℂ (u * s ^ 2) (0 * 1 ^ 2) = diag2 ℂ 1 0 := by rw [hval]; simp
  rwa [heq] at hstep

private lemma diag2_congr_C_one_one (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Congruent (diag2 ℂ u v) (diag2 ℂ 1 1) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u⁻¹ : ℂ) (by norm_num : 0 < 2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (v⁻¹ : ℂ) (by norm_num : 0 < 2)
  have hsu : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
    exact hu hs.symm
  have htv : t ≠ 0 := by
    intro h0
    rw [h0] at ht
    simp at ht
    exact hv ht.symm
  have hval : u * s ^ 2 = 1 := by rw [hs, mul_inv_cancel₀ hu]
  have hval2 : v * t ^ 2 = 1 := by rw [ht, mul_inv_cancel₀ hv]
  have hstep := diag2_scale_congr (K := ℂ) u v s t hsu htv
  have heq : diag2 ℂ (u * s ^ 2) (v * t ^ 2) = diag2 ℂ 1 1 := by rw [hval, hval2]
  rwa [heq] at hstep

private lemma diag2_normalize_C (u v : ℂ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B ∈ RepsC ∧ Congruent (diag2 ℂ u v) B := by
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv
      refine ⟨0, Or.inl rfl, ?_⟩
      rw [diag2_zero]
      exact cong_refl 0
    · refine ⟨diag2 ℂ 1 0, Or.inr (Or.inl rfl), ?_⟩
      exact cong_trans (diag2_swap_congr 0 v) (diag2_congr_C_one_zero v hv)
  · by_cases hv : v = 0
    · subst hv
      refine ⟨diag2 ℂ 1 0, Or.inr (Or.inl rfl), ?_⟩
      exact diag2_congr_C_one_zero u hu
    · refine ⟨diag2 ℂ 1 1, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      exact diag2_congr_C_one_one u v hu hv

private lemma diag2_congr_R_one_zero {a : ℝ} (ha : 0 < a) :
    Congruent (diag2 ℝ a 0) (diag2 ℝ 1 0) := by
  obtain ⟨s, hs, hval⟩ := real_scale_pos ha
  have h := diag2_scale_congr (K := ℝ) a 0 s 1 hs one_ne_zero
  have heq : diag2 ℝ (a * s ^ 2) (0 * 1 ^ 2) = diag2 ℝ 1 0 := by rw [hval]; simp
  rwa [heq] at h

private lemma diag2_congr_R_neg_one_zero {a : ℝ} (ha : a < 0) :
    Congruent (diag2 ℝ a 0) (diag2 ℝ (-1) 0) := by
  obtain ⟨s, hs, hval⟩ := real_scale_neg ha
  have h := diag2_scale_congr (K := ℝ) a 0 s 1 hs one_ne_zero
  have heq : diag2 ℝ (a * s ^ 2) (0 * 1 ^ 2) = diag2 ℝ (-1) 0 := by rw [hval]; simp
  rwa [heq] at h

private lemma diag2_congr_R_one_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Congruent (diag2 ℝ a b) (diag2 ℝ 1 1) := by
  obtain ⟨s, hs, hval⟩ := real_scale_pos ha
  obtain ⟨t, ht, hval2⟩ := real_scale_pos hb
  have h := diag2_scale_congr (K := ℝ) a b s t hs ht
  have heq : diag2 ℝ (a * s ^ 2) (b * t ^ 2) = diag2 ℝ 1 1 := by rw [hval, hval2]
  rwa [heq] at h

private lemma diag2_congr_R_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    Congruent (diag2 ℝ a b) (diag2 ℝ (-1) (-1)) := by
  obtain ⟨s, hs, hval⟩ := real_scale_neg ha
  obtain ⟨t, ht, hval2⟩ := real_scale_neg hb
  have h := diag2_scale_congr (K := ℝ) a b s t hs ht
  have heq : diag2 ℝ (a * s ^ 2) (b * t ^ 2) = diag2 ℝ (-1) (-1) := by rw [hval, hval2]
  rwa [heq] at h

private lemma diag2_congr_R_pos_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Congruent (diag2 ℝ a b) (diag2 ℝ 1 (-1)) := by
  obtain ⟨s, hs, hval⟩ := real_scale_pos ha
  obtain ⟨t, ht, hval2⟩ := real_scale_neg hb
  have h := diag2_scale_congr (K := ℝ) a b s t hs ht
  have heq : diag2 ℝ (a * s ^ 2) (b * t ^ 2) = diag2 ℝ 1 (-1) := by rw [hval, hval2]
  rwa [heq] at h

private lemma diag2_congr_R_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Congruent (diag2 ℝ a b) (diag2 ℝ (-1) 1) := by
  obtain ⟨s, hs, hval⟩ := real_scale_neg ha
  obtain ⟨t, ht, hval2⟩ := real_scale_pos hb
  have h := diag2_scale_congr (K := ℝ) a b s t hs ht
  have heq : diag2 ℝ (a * s ^ 2) (b * t ^ 2) = diag2 ℝ (-1) 1 := by rw [hval, hval2]
  rwa [heq] at h

private lemma diag2_normalize_R (u v : ℝ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ RepsR ∧ Congruent (diag2 ℝ u v) B := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · exact ⟨diag2 ℝ (-1) (-1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        diag2_congr_R_neg_neg hu hv⟩
    · refine ⟨diag2 ℝ (-1) 0, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [hv]
      exact diag2_congr_R_neg_one_zero hu
    · have h1 : Congruent (diag2 ℝ u v) (diag2 ℝ (-1) 1) := diag2_congr_R_neg_pos hu hv
      have h2 : Congruent (diag2 ℝ (-1) 1) (diag2 ℝ 1 (-1)) := diag2_swap_congr (-1) 1
      exact ⟨diag2 ℝ 1 (-1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        cong_trans h1 h2⟩
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · have h1 : Congruent (diag2 ℝ 0 v) (diag2 ℝ v 0) := diag2_swap_congr 0 v
      have h2 : Congruent (diag2 ℝ v 0) (diag2 ℝ (-1) 0) := diag2_congr_R_neg_one_zero hv
      refine ⟨diag2 ℝ (-1) 0, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [hu]
      exact cong_trans h1 h2
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [hu, hv, diag2_zero]
      exact cong_refl 0
    · have h1 : Congruent (diag2 ℝ 0 v) (diag2 ℝ v 0) := diag2_swap_congr 0 v
      have h2 : Congruent (diag2 ℝ v 0) (diag2 ℝ 1 0) := diag2_congr_R_one_zero hv
      refine ⟨diag2 ℝ 1 0, Or.inr (Or.inl rfl), ?_⟩
      rw [hu]
      exact cong_trans h1 h2
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · exact ⟨diag2 ℝ 1 (-1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        diag2_congr_R_pos_neg hu hv⟩
    · refine ⟨diag2 ℝ 1 0, Or.inr (Or.inl rfl), ?_⟩
      rw [hv]
      exact diag2_congr_R_one_zero hu
    · exact ⟨diag2 ℝ 1 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        diag2_congr_R_one_one hu hv⟩

/-! ### 非对称情形的归一化与 $\operatorname{SL}_2$ 化简 -/

private lemma normalize_skewCoeff {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) (hc : skewCoeff A ≠ 0) :
    ∃ A1 : Matrix (Fin 2) (Fin 2) K, Congruent A A1 ∧ skewCoeff A1 = 1 := by
  let P := diag2 K (skewCoeff A)⁻¹ 1
  have hPdet : P.det = (skewCoeff A)⁻¹ := by
    simp [P, diag2, Matrix.det_fin_two]
  have hPunit : IsUnit P.det := by
    rw [hPdet]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hc)
  refine ⟨Pᵀ * A * P, ⟨P, hPunit, rfl⟩, ?_⟩
  rw [skewCoeff_congr h2 P A, hPdet, inv_mul_cancel₀ hc]

private lemma eq_skewJ_of_symPart_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hs : symPart A = 0) (hc : skewCoeff A = 1) :
    A = skewJ K := by
  rw [eq_of_symPart_skewCoeff h2 A, hs, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ]

private lemma exists_q_ne_zero_of_symm_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {S : Matrix (Fin 2) (Fin 2) K} (hS : S.IsSymm) (hne : S ≠ 0) :
    ∃ v : Fin 2 → K, q S v ≠ 0 := by
  have h10 : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hS 0) 1
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using this
  by_cases h00 : S 0 0 = 0
  · by_cases h11 : S 1 1 = 0
    · have h01 : S 0 1 ≠ 0 := by
        intro h01
        apply hne
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
      refine ⟨![1, 1], ?_⟩
      have hq : q S ![1, 1] = 2 * S 0 1 := by
        simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h11, h10]
        ring
      rw [hq]
      exact mul_ne_zero h2 h01
    · refine ⟨![0, 1], ?_⟩
      have hq : q S ![0, 1] = S 1 1 := by
        simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hq]
      exact h11
  · refine ⟨![1, 0], ?_⟩
    have hq : q S ![1, 0] = S 0 0 := by
      simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hq]
    exact h00

private lemma sl2_first_entry_eq {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) (hc : skewCoeff A = 1)
    {ε : K} (hε : ε ≠ 0) (v : Fin 2 → K) (hv : q (symPart A) v = ε) :
    ∃ A2 : Matrix (Fin 2) (Fin 2) K,
      Congruent A A2 ∧ skewCoeff A2 = 1 ∧ (symPart A2) 0 0 = ε := by
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hv0 : v = 0 := by
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rw [hv0] at hv
    simp [q] at hv
    exact hε hv.symm
  by_cases hv0 : v 0 ≠ 0
  · let P : Matrix (Fin 2) (Fin 2) K := !![v 0, 0; v 1, (v 0)⁻¹]
    have hPdet : P.det = 1 := by
      simp [P, Matrix.det_fin_two]
      field_simp [hv0]
    refine ⟨Pᵀ * A * P, ⟨P, by rw [hPdet]; exact isUnit_one, rfl⟩, ?_, ?_⟩
    · rw [skewCoeff_congr h2 P A, hPdet, hc, one_mul]
    · rw [symPart_congr h2 P A, ← hv]
      simp [P, q, symPart, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := hvne.resolve_left (not_not.mpr hv0)
    let P : Matrix (Fin 2) (Fin 2) K := !![0, -(v 1)⁻¹; v 1, 0]
    have hPdet : P.det = 1 := by
      simp [P, Matrix.det_fin_two]
      field_simp [hv1]
    refine ⟨Pᵀ * A * P, ⟨P, by rw [hPdet]; exact isUnit_one, rfl⟩, ?_, ?_⟩
    · rw [skewCoeff_congr h2 P A, hPdet, hc, one_mul]
    · rw [symPart_congr h2 P A, ← hv]
      simp [P, q, symPart, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hv0]
      ring

private lemma sl2_reduce_to_diag {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) (hc : skewCoeff A = 1)
    (ε : K) (hε : ε ≠ 0) (v : Fin 2 → K) (hv : q (symPart A) v = ε) :
    ∃ d : K, Congruent A !![ε, 1; -1, d] := by
  obtain ⟨A2, hA2cong, hA2c, hA200⟩ := sl2_first_entry_eq h2 A hc hε v hv
  let b := (symPart A2) 0 1
  let P3 : Matrix (Fin 2) (Fin 2) K := !![1, -(b / ε); 0, 1]
  have hP3det : P3.det = 1 := by simp [P3, Matrix.det_fin_two]
  let A3 := P3ᵀ * A2 * P3
  have hA3cong : Congruent A A3 :=
    cong_trans hA2cong ⟨P3, by rw [hP3det]; exact isUnit_one, rfl⟩
  have hA3c : skewCoeff A3 = 1 := by
    simp only [A3]
    rw [skewCoeff_congr h2 P3 A2, hP3det, hA2c, one_mul]
  have hS3 : symPart A3 = P3ᵀ * symPart A2 * P3 := symPart_congr h2 P3 A2
  have hS3_00 : (symPart A3) 0 0 = ε := by
    rw [hS3]
    simp [P3, Matrix.mul_apply, Fin.sum_univ_two, hA200]
  have hS3_01 : (symPart A3) 0 1 = 0 := by
    have hS2_10 : (symPart A2) 1 0 = b := by simp [b, symPart]
    rw [hS3]
    simp only [P3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hA200, hS2_10]
    dsimp [b]
    field_simp [hε]
    ring
  let d := (symPart A3) 1 1
  refine ⟨d, ?_⟩
  have hA3eq : A3 = !![ε, 1; -1, d] := by
    have heq := eq_of_symPart_skewCoeff h2 A3
    rw [hS3_00, hS3_01, hA3c] at heq
    rw [heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d]
  rwa [hA3eq] at hA3cong

private lemma nonSym_normalize_C (A : Matrix (Fin 2) (Fin 2) ℂ) (hc : skewCoeff A ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B ∈ RepsC ∧ Congruent A B := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨A1, hA1cong, hA1c⟩ := normalize_skewCoeff h2 A hc
  by_cases hs : symPart A1 = 0
  · refine ⟨skewJ ℂ, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    rwa [eq_skewJ_of_symPart_zero h2 hs hA1c] at hA1cong
  · obtain ⟨v0, hv0⟩ := exists_q_ne_zero_of_symm_ne_zero h2 (symPart_isSymm A1) hs
    obtain ⟨s, hs2⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((q (symPart A1) v0)⁻¹ : ℂ) (by norm_num : 0 < 2)
    have hqv : q (symPart A1) (s • v0) = 1 := by
      rw [q_smul, hs2, inv_mul_cancel₀ hv0]
    obtain ⟨ρ, hρ⟩ := sl2_reduce_to_diag h2 A1 hA1c 1 one_ne_zero (s • v0) hqv
    refine ⟨nonSymRepPos ℂ ρ, Or.inr (Or.inr (Or.inr (Or.inr ⟨ρ, rfl⟩))),
      cong_trans hA1cong hρ⟩

private lemma nonSym_normalize_R (A : Matrix (Fin 2) (Fin 2) ℝ) (hc : skewCoeff A ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ RepsR ∧ Congruent A B := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨A1, hA1cong, hA1c⟩ := normalize_skewCoeff h2 A hc
  by_cases hs : symPart A1 = 0
  · refine ⟨skewJ ℝ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩
    rwa [eq_skewJ_of_symPart_zero h2 hs hA1c] at hA1cong
  · by_cases hpos : ∃ v : Fin 2 → ℝ, 0 < q (symPart A1) v
    · obtain ⟨v0, hv0⟩ := hpos
      obtain ⟨s, _, hsval⟩ := real_scale_pos hv0
      have hqv : q (symPart A1) (s • v0) = 1 := by
        rw [q_smul, mul_comm, hsval]
      obtain ⟨ρ, hρ⟩ := sl2_reduce_to_diag h2 A1 hA1c 1 one_ne_zero (s • v0) hqv
      refine ⟨nonSymRepPos ℝ ρ,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, rfl⟩))))))),
        cong_trans hA1cong hρ⟩
    · obtain ⟨v0, hv0ne⟩ := exists_q_ne_zero_of_symm_ne_zero h2 (symPart_isSymm A1) hs
      have hv0neg : q (symPart A1) v0 < 0 := by
        have hle : q (symPart A1) v0 ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hpos ⟨v0, hgt⟩
        exact lt_of_le_of_ne hle hv0ne
      obtain ⟨s, _, hsval⟩ := real_scale_neg hv0neg
      have hqv : q (symPart A1) (s • v0) = -1 := by
        rw [q_smul, mul_comm, hsval]
      obtain ⟨d, hd⟩ := sl2_reduce_to_diag h2 A1 hA1c (-1) (by norm_num) (s • v0) hqv
      have hd_le : d ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hsymCong :
            Congruent (symPart A1) (symPart (!![-1, 1; -1, d] : Matrix (Fin 2) (Fin 2) ℝ)) :=
          cong_symPart h2 hd
        have hSmat : symPart (!![-1, 1; -1, d] : Matrix (Fin 2) (Fin 2) ℝ) = diag2 ℝ (-1) d := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [symPart, diag2]
        rw [hSmat] at hsymCong
        have hpos_d : ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ (-1) d) v := by
          refine ⟨![0, 1], ?_⟩
          simpa [q_diag2] using hgt
        exact hpos ((cong_q_exists_iff hsymCong (fun x => 0 < x)).mpr hpos_d)
      refine ⟨nonSymRepNeg ℝ (-d),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨-d, by linarith, rfl⟩))))))),
        ?_⟩
      have hmat : nonSymRepNeg ℝ (-d) = !![-1, 1; -1, d] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonSymRepNeg]
      rw [hmat]
      exact cong_trans hA1cong hd

/-! ### 代表元的唯一性（两两不合同） -/

private lemma q_pos_P : ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ 1 0) v := by
  refine ⟨![1, 0], ?_⟩
  simp [q_diag2]

private lemma q_no_pos_N : ¬ ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ (-1) 0) v := by
  rintro ⟨v, hv⟩
  simp only [q_diag2] at hv
  nlinarith [sq_nonneg (v 0)]

private lemma q_pos_I : ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ 1 1) v := by
  refine ⟨![1, 0], ?_⟩
  simp [q_diag2]

private lemma q_no_pos_M : ¬ ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ (-1) (-1)) v := by
  rintro ⟨v, hv⟩
  simp only [q_diag2] at hv
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma q_pos_H : ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ 1 (-1)) v := by
  refine ⟨![1, 0], ?_⟩
  simp [q_diag2]

private lemma q_neg_H : ∃ v : Fin 2 → ℝ, q (diag2 ℝ 1 (-1)) v < 0 := by
  refine ⟨![0, 1], ?_⟩
  simp [q_diag2]

private lemma q_no_neg_I : ¬ ∃ v : Fin 2 → ℝ, q (diag2 ℝ 1 1) v < 0 := by
  rintro ⟨v, hv⟩
  simp only [q_diag2] at hv
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma q_pos_diag1 (ρ : ℝ) : ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ 1 ρ) v := by
  refine ⟨![1, 0], ?_⟩
  simp [q_diag2]

private lemma q_no_pos_diagNeg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ¬ ∃ v : Fin 2 → ℝ, 0 < q (diag2 ℝ (-1) (-ρ)) v := by
  rintro ⟨v, hv⟩
  simp only [q_diag2] at hv
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma congruent_symm_repsC_eq {B1 B2 : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : B1 = 0 ∨ B1 = diag2 ℂ 1 0 ∨ B1 = diag2 ℂ 1 1)
    (h2 : B2 = 0 ∨ B2 = diag2 ℂ 1 0 ∨ B2 = diag2 ℂ 1 1)
    (h : Congruent B1 B2) : B1 = B2 := by
  by_cases hz1 : B1 = 0
  · rw [hz1, (cong_zero_iff h).mp hz1]
  · by_cases hz2 : B2 = 0
    · exact absurd ((cong_zero_iff h).mpr hz2) hz1
    · by_cases hd1 : B1.det = 0
      · have hd2 : B2.det = 0 := (cong_det_zero_iff h).mp hd1
        have hb1 : B1 = diag2 ℂ 1 0 := by
          rcases h1 with h' | h' | h'
          · exact absurd h' hz1
          · exact h'
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
        have hb2 : B2 = diag2 ℂ 1 0 := by
          rcases h2 with h' | h' | h'
          · exact absurd h' hz2
          · exact h'
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
        rw [hb1, hb2]
      · have hd2 : B2.det ≠ 0 := by
          intro h2d
          exact hd1 ((cong_det_zero_iff h).mpr h2d)
        have hb1 : B1 = diag2 ℂ 1 1 := by
          rcases h1 with h' | h' | h'
          · exact absurd h' hz1
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
          · exact h'
        have hb2 : B2 = diag2 ℂ 1 1 := by
          rcases h2 with h' | h' | h'
          · exact absurd h' hz2
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
          · exact h'
        rw [hb1, hb2]

private lemma congruent_symm_repsR_eq {B1 B2 : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : B1 = 0 ∨ B1 = diag2 ℝ 1 0 ∨ B1 = diag2 ℝ (-1) 0 ∨
      B1 = diag2 ℝ 1 1 ∨ B1 = diag2 ℝ (-1) (-1) ∨ B1 = diag2 ℝ 1 (-1))
    (h2 : B2 = 0 ∨ B2 = diag2 ℝ 1 0 ∨ B2 = diag2 ℝ (-1) 0 ∨
      B2 = diag2 ℝ 1 1 ∨ B2 = diag2 ℝ (-1) (-1) ∨ B2 = diag2 ℝ 1 (-1))
    (h : Congruent B1 B2) : B1 = B2 := by
  by_cases hz1 : B1 = 0
  · rw [hz1, (cong_zero_iff h).mp hz1]
  · by_cases hz2 : B2 = 0
    · exact absurd ((cong_zero_iff h).mpr hz2) hz1
    · by_cases hd1 : B1.det = 0
      · have hd2 : B2.det = 0 := (cong_det_zero_iff h).mp hd1
        have hb1 : B1 = diag2 ℝ 1 0 ∨ B1 = diag2 ℝ (-1) 0 := by
          rcases h1 with h' | h' | h' | h' | h' | h'
          · exact absurd h' hz1
          · exact Or.inl h'
          · exact Or.inr h'
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
        have hb2 : B2 = diag2 ℝ 1 0 ∨ B2 = diag2 ℝ (-1) 0 := by
          rcases h2 with h' | h' | h' | h' | h' | h'
          · exact absurd h' hz2
          · exact Or.inl h'
          · exact Or.inr h'
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
        rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · rfl
        · exfalso
          exact q_no_pos_N ((cong_q_exists_iff h (fun x => 0 < x)).mp q_pos_P)
        · exfalso
          exact q_no_pos_N ((cong_q_exists_iff h (fun x => 0 < x)).mpr q_pos_P)
        · rfl
      · have hd2 : B2.det ≠ 0 := by
          intro h2d
          exact hd1 ((cong_det_zero_iff h).mpr h2d)
        have hb1 : B1 = diag2 ℝ 1 1 ∨ B1 = diag2 ℝ (-1) (-1) ∨ B1 = diag2 ℝ 1 (-1) := by
          rcases h1 with h' | h' | h' | h' | h' | h'
          · exact absurd h' hz1
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
          · rw [h'] at hd1; simp [diag2, Matrix.det_fin_two] at hd1
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
        have hb2 : B2 = diag2 ℝ 1 1 ∨ B2 = diag2 ℝ (-1) (-1) ∨ B2 = diag2 ℝ 1 (-1) := by
          rcases h2 with h' | h' | h' | h' | h' | h'
          · exact absurd h' hz2
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
          · rw [h'] at hd2; simp [diag2, Matrix.det_fin_two] at hd2
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
        rcases hb1 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl
        · rfl
        · exfalso; exact q_no_pos_M ((cong_q_exists_iff h (fun x => 0 < x)).mp q_pos_I)
        · exfalso; exact q_no_neg_I ((cong_q_exists_iff h (fun x => x < 0)).mpr q_neg_H)
        · exfalso; exact q_no_pos_M ((cong_q_exists_iff h (fun x => 0 < x)).mpr q_pos_I)
        · rfl
        · exfalso; exact q_no_pos_M ((cong_q_exists_iff h (fun x => 0 < x)).mpr q_pos_H)
        · exfalso; exact q_no_neg_I ((cong_q_exists_iff h (fun x => x < 0)).mp q_neg_H)
        · exfalso; exact q_no_pos_M ((cong_q_exists_iff h (fun x => 0 < x)).mp q_pos_H)
        · rfl

private lemma congruent_repsC_eq {B1 B2 : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : B1 ∈ RepsC) (h2 : B2 ∈ RepsC) (h : Congruent B1 B2) : B1 = B2 := by
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  simp only [RepsC, Set.mem_ofPred_eq] at h1 h2
  by_cases hc1 : skewCoeff B1 = 0
  · have hc2 : skewCoeff B2 = 0 := (cong_skewCoeff_zero_iff htwo h).mp hc1
    have hs1 : B1 = 0 ∨ B1 = diag2 ℂ 1 0 ∨ B1 = diag2 ℂ 1 1 := by
      rcases h1 with rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [skewCoeff_skewJ htwo] at hc1; exact absurd hc1 one_ne_zero
      · rw [skewCoeff_nonSymRepPos htwo] at hc1; exact absurd hc1 one_ne_zero
    have hs2 : B2 = 0 ∨ B2 = diag2 ℂ 1 0 ∨ B2 = diag2 ℂ 1 1 := by
      rcases h2 with rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [skewCoeff_skewJ htwo] at hc2; exact absurd hc2 one_ne_zero
      · rw [skewCoeff_nonSymRepPos htwo] at hc2; exact absurd hc2 one_ne_zero
    exact congruent_symm_repsC_eq hs1 hs2 h
  · have hc2 : skewCoeff B2 ≠ 0 := fun h0 => hc1 ((cong_skewCoeff_zero_iff htwo h).mpr h0)
    have hn1 : B1 = skewJ ℂ ∨ ∃ ρ : ℂ, B1 = nonSymRepPos ℂ ρ := by
      rcases h1 with rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩
      · exact absurd skewCoeff_zero_mat hc1
      · exact absurd (skewCoeff_diag2 1 0) hc1
      · exact absurd (skewCoeff_diag2 1 1) hc1
      · exact Or.inl rfl
      · exact Or.inr ⟨ρ, rfl⟩
    have hn2 : B2 = skewJ ℂ ∨ ∃ ρ : ℂ, B2 = nonSymRepPos ℂ ρ := by
      rcases h2 with rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩
      · exact absurd skewCoeff_zero_mat hc2
      · exact absurd (skewCoeff_diag2 1 0) hc2
      · exact absurd (skewCoeff_diag2 1 1) hc2
      · exact Or.inl rfl
      · exact Or.inr ⟨ρ, rfl⟩
    have hsymCong : Congruent (symPart B1) (symPart B2) := cong_symPart htwo h
    rcases hn1 with rfl | ⟨ρ1, rfl⟩ <;> rcases hn2 with rfl | ⟨ρ2, rfl⟩
    · rfl
    · exfalso
      have hz : symPart (nonSymRepPos ℂ ρ2) = 0 := (cong_zero_iff hsymCong).mp symPart_skewJ
      rw [symPart_nonSymRepPos] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · exfalso
      have hz : symPart (nonSymRepPos ℂ ρ1) = 0 := (cong_zero_iff hsymCong).mpr symPart_skewJ
      rw [symPart_nonSymRepPos] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · have hdet := cong_symPart_det_eq_of_skewCoeff_one htwo h
        (skewCoeff_nonSymRepPos htwo ρ1) (skewCoeff_nonSymRepPos htwo ρ2)
      rw [symPart_nonSymRepPos, symPart_nonSymRepPos] at hdet
      have hρ : ρ1 = ρ2 := by simpa [diag2, Matrix.det_fin_two] using hdet
      rw [hρ]

private lemma congruent_repsR_eq {B1 B2 : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : B1 ∈ RepsR) (h2 : B2 ∈ RepsR) (h : Congruent B1 B2) : B1 = B2 := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  simp only [RepsR, Set.mem_ofPred_eq] at h1 h2
  by_cases hc1 : skewCoeff B1 = 0
  · have hc2 : skewCoeff B2 = 0 := (cong_skewCoeff_zero_iff htwo h).mp hc1
    have hs1 : B1 = 0 ∨ B1 = diag2 ℝ 1 0 ∨ B1 = diag2 ℝ (-1) 0 ∨
        B1 = diag2 ℝ 1 1 ∨ B1 = diag2 ℝ (-1) (-1) ∨ B1 = diag2 ℝ 1 (-1) := by
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩ | ⟨ρ, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rw [skewCoeff_skewJ htwo] at hc1; exact absurd hc1 one_ne_zero
      · rw [skewCoeff_nonSymRepPos htwo] at hc1; exact absurd hc1 one_ne_zero
      · rw [skewCoeff_nonSymRepNeg htwo] at hc1; exact absurd hc1 one_ne_zero
    have hs2 : B2 = 0 ∨ B2 = diag2 ℝ 1 0 ∨ B2 = diag2 ℝ (-1) 0 ∨
        B2 = diag2 ℝ 1 1 ∨ B2 = diag2 ℝ (-1) (-1) ∨ B2 = diag2 ℝ 1 (-1) := by
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩ | ⟨ρ, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rw [skewCoeff_skewJ htwo] at hc2; exact absurd hc2 one_ne_zero
      · rw [skewCoeff_nonSymRepPos htwo] at hc2; exact absurd hc2 one_ne_zero
      · rw [skewCoeff_nonSymRepNeg htwo] at hc2; exact absurd hc2 one_ne_zero
    exact congruent_symm_repsR_eq hs1 hs2 h
  · have hc2 : skewCoeff B2 ≠ 0 := fun h0 => hc1 ((cong_skewCoeff_zero_iff htwo h).mpr h0)
    have hn1 : B1 = skewJ ℝ ∨ (∃ ρ : ℝ, B1 = nonSymRepPos ℝ ρ) ∨
        (∃ ρ : ℝ, 0 ≤ ρ ∧ B1 = nonSymRepNeg ℝ ρ) := by
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact absurd skewCoeff_zero_mat hc1
      · exact absurd (skewCoeff_diag2 1 0) hc1
      · exact absurd (skewCoeff_diag2 (-1) 0) hc1
      · exact absurd (skewCoeff_diag2 1 1) hc1
      · exact absurd (skewCoeff_diag2 (-1) (-1)) hc1
      · exact absurd (skewCoeff_diag2 1 (-1)) hc1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ρ, rfl⟩)
      · exact Or.inr (Or.inr ⟨ρ, hρ, rfl⟩)
    have hn2 : B2 = skewJ ℝ ∨ (∃ ρ : ℝ, B2 = nonSymRepPos ℝ ρ) ∨
        (∃ ρ : ℝ, 0 ≤ ρ ∧ B2 = nonSymRepNeg ℝ ρ) := by
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact absurd skewCoeff_zero_mat hc2
      · exact absurd (skewCoeff_diag2 1 0) hc2
      · exact absurd (skewCoeff_diag2 (-1) 0) hc2
      · exact absurd (skewCoeff_diag2 1 1) hc2
      · exact absurd (skewCoeff_diag2 (-1) (-1)) hc2
      · exact absurd (skewCoeff_diag2 1 (-1)) hc2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ρ, rfl⟩)
      · exact Or.inr (Or.inr ⟨ρ, hρ, rfl⟩)
    have hsymCong : Congruent (symPart B1) (symPart B2) := cong_symPart htwo h
    rcases hn1 with rfl | ⟨ρ1, rfl⟩ | ⟨ρ1, hρ1, rfl⟩ <;>
      rcases hn2 with rfl | ⟨ρ2, rfl⟩ | ⟨ρ2, hρ2, rfl⟩
    · rfl
    · exfalso
      have hz : symPart (nonSymRepPos ℝ ρ2) = 0 := (cong_zero_iff hsymCong).mp symPart_skewJ
      rw [symPart_nonSymRepPos] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · exfalso
      have hz : symPart (nonSymRepNeg ℝ ρ2) = 0 := (cong_zero_iff hsymCong).mp symPart_skewJ
      rw [symPart_nonSymRepNeg] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · exfalso
      have hz : symPart (nonSymRepPos ℝ ρ1) = 0 := (cong_zero_iff hsymCong).mpr symPart_skewJ
      rw [symPart_nonSymRepPos] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · have hdet := cong_symPart_det_eq_of_skewCoeff_one htwo h
        (skewCoeff_nonSymRepPos htwo ρ1) (skewCoeff_nonSymRepPos htwo ρ2)
      rw [symPart_nonSymRepPos, symPart_nonSymRepPos] at hdet
      have hρ : ρ1 = ρ2 := by simpa [diag2, Matrix.det_fin_two] using hdet
      rw [hρ]
    · exfalso
      rw [symPart_nonSymRepPos, symPart_nonSymRepNeg] at hsymCong
      exact q_no_pos_diagNeg hρ2 ((cong_q_exists_iff hsymCong (fun x => 0 < x)).mp (q_pos_diag1 ρ1))
    · exfalso
      have hz : symPart (nonSymRepNeg ℝ ρ1) = 0 := (cong_zero_iff hsymCong).mpr symPart_skewJ
      rw [symPart_nonSymRepNeg] at hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [diag2] at h00
    · exfalso
      rw [symPart_nonSymRepNeg, symPart_nonSymRepPos] at hsymCong
      exact q_no_pos_diagNeg hρ1
        ((cong_q_exists_iff hsymCong (fun x => 0 < x)).mpr (q_pos_diag1 ρ2))
    · have hdet := cong_symPart_det_eq_of_skewCoeff_one htwo h
        (skewCoeff_nonSymRepNeg htwo ρ1) (skewCoeff_nonSymRepNeg htwo ρ2)
      rw [symPart_nonSymRepNeg, symPart_nonSymRepNeg] at hdet
      have hρ : ρ1 = ρ2 := by simpa [diag2, Matrix.det_fin_two] using hdet
      rw [hρ]

/-! ### 主定理 -/

theorem p3_1 : p3_1_stmt := by
  intro A
  have hex : ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B ∈ RepsC ∧ Congruent A B := by
    by_cases hc : skewCoeff A = 0
    · have hA : A.IsSymm := isSymm_of_skewCoeff_eq_zero (by norm_num : (2 : ℂ) ≠ 0) hc
      obtain ⟨u, v, hdiag⟩ := symm_diagonalizable (K := ℂ) (by norm_num : (2 : ℂ) ≠ 0) A hA
      obtain ⟨B, hBmem, hBcong⟩ := diag2_normalize_C u v
      exact ⟨B, hBmem, cong_trans hdiag hBcong⟩
    · exact nonSym_normalize_C A hc
  obtain ⟨B, hBmem, hAB⟩ := hex
  refine ⟨B, ⟨hBmem, hAB⟩, ?_⟩
  intro B' hB'
  exact congruent_repsC_eq hB'.1 hBmem (cong_trans (cong_symm hB'.2) hAB)

theorem p3_2 : p3_2_stmt := by
  intro A
  have hex : ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ RepsR ∧ Congruent A B := by
    by_cases hc : skewCoeff A = 0
    · have hA : A.IsSymm := isSymm_of_skewCoeff_eq_zero (by norm_num : (2 : ℝ) ≠ 0) hc
      obtain ⟨u, v, hdiag⟩ := symm_diagonalizable (K := ℝ) (by norm_num : (2 : ℝ) ≠ 0) A hA
      obtain ⟨B, hBmem, hBcong⟩ := diag2_normalize_R u v
      exact ⟨B, hBmem, cong_trans hdiag hBcong⟩
    · exact nonSym_normalize_R A hc
  obtain ⟨B, hBmem, hAB⟩ := hex
  refine ⟨B, ⟨hBmem, hAB⟩, ?_⟩
  intro B' hB'
  exact congruent_repsR_eq hB'.1 hBmem (cong_trans (cong_symm hB'.2) hAB)

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma111.final.y2024_spring.p3
