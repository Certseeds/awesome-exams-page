module

public import awesome_exams.ma111.final.y2024_spring.p8_4.statement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p8_4

open awesome_exams.ma111.final.y2024_spring.p8

public section

/-!
# 2024 春 高等代数 II 期末 第 8 题（8-4）：解答

目标：设 $p = x^D + \sum_{i<D} c_i x^i = \prod_{i<t} (x - \lambda_i)^{d_i}$，其中
$\lambda_i$ 两两互异、$d_i > 0$，$C = \operatorname{comp} D c$ 为 $p$ 的友矩阵。
要证存在可逆矩阵 $P$ 使 $C = P J P^{-1}$，其中
$J = \bigoplus_i J_{d_i}(\lambda_i)$ 为 `p8.jordanForm t d lam`。

证明路线：在标准基 $e_0, \dots, e_{D-1}$ 下，友矩阵 $C$ 由
$C e_k = e_{k+1}$（$k+1<D$）与 $C e_{D-1} = -\sum_i c_i e_i$ 决定，
且 $e_0$ 是循环向量。令 $Y_i = X - \lambda_i$，$E_i = \prod_{j \ne i} Y_j^{d_j}$，
并取列向量
$$w_{i,k} := E_i(C)\,(C - \lambda_i)^{d_i - 1 - k} e_0 \qquad (0 \le k < d_i).$$
则 $C w_{i,k} = \lambda_i w_{i,k} + w_{i,k-1}$（$k>0$），$C w_{i,0} = \lambda_i w_{i,0}$；
以 $w_{i,k}$ 为列排成矩阵 $P$ 后即有 $C P = P J$。最后证明这 $D$ 个列向量线性无关
（等价于 $P$ 可逆）：它们对应的多项式 $E_i Y_i^{d_i-1-k}$ 的任意线性组合次数 $< D$，
若其零化 $e_0$ 则由 `p8_3` 型循环向量引理该组合为零多项式，再在模 $Y_i^{d_i}$ 下逐块比较即得
所有系数为零。
-/

/-- 标准基向量：第 `k` 个坐标为 `1`，其余为 `0`（`k` 越界时为零向量）。 -/
private def stdBasis (D : ℕ) (k : ℕ) : Fin D → ℂ :=
  fun i => if i.val = k then 1 else 0

private lemma stdBasis_eq_single {D : ℕ} {k : ℕ} (hk : k < D) :
    stdBasis D k = Pi.single (⟨k, hk⟩ : Fin D) 1 := by
  funext i
  rw [Pi.single_apply]
  by_cases h : i = ⟨k, hk⟩
  · subst h
    simp [stdBasis]
  · have hv : i.val ≠ k := fun hv => h (Fin.ext hv)
    simp [stdBasis, h, hv]

/-- 友矩阵 `comp D c` 把 `stdBasis D k` 送到 `stdBasis D (k+1)`（当 `k+1 < D`）。 -/
private lemma comp_mulVec_stdBasis {D : ℕ} (c : Fin D → ℂ) {k : ℕ} (hk : k + 1 < D) :
    comp D c *ᵥ stdBasis D k = stdBasis D (k + 1) := by
  have hkD : k < D := by omega
  rw [stdBasis_eq_single hkD, Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply]
  simp only [stdBasis, comp]
  have hne : k ≠ D - 1 := by omega
  rw [ite_eq_right hne]

/-- 友矩阵 `comp D c` 把最后一个标准基向量送到 `-c`（最后一列）。 -/
private lemma comp_mulVec_stdBasis_last {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
    comp D c *ᵥ stdBasis D (D - 1) = fun r : Fin D => -c r := by
  have hDm : D - 1 < D := by omega
  rw [stdBasis_eq_single hDm, Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply]
  simp [comp]

/-- `(comp D c)^k` 作用在 `stdBasis D 0` 上得到 `stdBasis D k`（当 `k < D`）。 -/
private lemma pow_mulVec_stdBasis {D : ℕ} (c : Fin D → ℂ) :
    ∀ k : ℕ, k < D → (comp D c) ^ k *ᵥ stdBasis D 0 = stdBasis D k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k < D := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk']
    exact comp_mulVec_stdBasis c hk

/-- `∑ i, c i • stdBasis D i` 还原出系数向量 `c`。 -/
private lemma sum_smul_stdBasis {D : ℕ} (c : Fin D → ℂ) :
    (∑ i : Fin D, c i • stdBasis D i.val) = fun r : Fin D => c r := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hne
    have hbv : r.val ≠ b.val := fun h => hne (Fin.ext h.symm)
    simp [hbv]
  · intro hnot
    exact absurd (Finset.mem_univ r) hnot

/-- `C^D e_0` 等于最后一列 `-c`。 -/
private lemma pow_mulVec_stdBasis_top {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
    (comp D c) ^ D *ᵥ stdBasis D 0 = fun r : Fin D => -c r := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_stdBasis c n (by omega)]
  exact comp_mulVec_stdBasis_last (by omega) c

/-- `polyP D c` 在友矩阵 `C = comp D c` 处取值后零化循环向量 `e_0`：
`p(C) e_0 = 0`。 -/
private lemma polyP_aeval_mulVec_stdBasis_zero {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
    Polynomial.aeval (comp D c) (polyP D c) *ᵥ stdBasis D 0 = 0 := by
  have h_eval : Polynomial.aeval (comp D c) (polyP D c)
      = (comp D c) ^ D + ∑ i : Fin D, (c i) • (comp D c) ^ i.val := by
    simp only [polyP, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_C, map_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hpowD : (comp D c) ^ D *ᵥ stdBasis D 0 = fun r : Fin D => -c r :=
    pow_mulVec_stdBasis_top hD c
  have hpow : ∀ i : Fin D, (comp D c) ^ i.val *ᵥ stdBasis D 0 = stdBasis D i.val :=
    fun i => pow_mulVec_stdBasis c i.val i.isLt
  rw [h_eval, Matrix.add_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, hpow]
  rw [hpowD, sum_smul_stdBasis]
  funext r
  simp

/-- 循环向量版本的第 8-3 题：若次数 `≤ D-1` 的多项式 `q` 零化循环向量
`e_0`（即 `q(C) e_0 = 0`），则 `q = 0`。 -/
private lemma eq_zero_of_aeval_mulVec_stdBasis_zero {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ)
    (q : Polynomial ℂ) (hdeg : q.natDegree ≤ D - 1)
    (hq : Polynomial.aeval (comp D c) q *ᵥ stdBasis D 0 = 0) : q = 0 := by
  have hpow : ∀ k < q.natDegree + 1, q.coeff k = 0 := by
    intro k hk
    have hkd : k < D := by omega
    have hsum : ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • stdBasis D i = 0 := by
      have h := hq
      rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec] at h
      simp only [Matrix.smul_mulVec] at h
      have hterm : ∀ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i • ((comp D c) ^ i *ᵥ stdBasis D 0) = q.coeff i • stdBasis D i := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [pow_mulVec_stdBasis c i (by omega)]
      rwa [Finset.sum_congr rfl hterm] at h
    have hk0 := congrArg (fun v : Fin D → ℂ => v ⟨k, hkd⟩) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, stdBasis] at hk0
    have hsumk : ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i * (if k = i then (1 : ℂ) else 0) = q.coeff k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne
        have hkb : k ≠ b := Ne.symm hne
        simp [hkb]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    rw [hsumk] at hk0
    exact hk0
  rw [Polynomial.as_sum_range q]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hpow i hi]
  simp

/-! ### 多项式 `Y_i`、`E_i` 及其次数 -/

/-- `Y i = X - C (lam i)`。 -/
private noncomputable def polyY {t : ℕ} (lam : Fin t → ℂ) (i : Fin t) : Polynomial ℂ :=
  Polynomial.X - Polynomial.C (lam i)

/-- `E i = ∏_{j ≠ i} Y_j^{d_j}`。 -/
private noncomputable def polyE {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ) (i : Fin t) :
    Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (polyY lam j) ^ (d j)

private lemma polyY_add_C {t : ℕ} (lam : Fin t → ℂ) (i : Fin t) :
    polyY lam i + Polynomial.C (lam i) = Polynomial.X := by
  simp [polyY]

private lemma polyE_mul_pow {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ) (i : Fin t) :
    polyE d lam i * (polyY lam i) ^ (d i) = ∏ j : Fin t, (polyY lam j) ^ (d j) := by
  unfold polyE
  exact Finset.prod_erase_mul Finset.univ (fun j => (polyY lam j) ^ (d j)) (Finset.mem_univ i)

private lemma natDegree_polyY_pow {t : ℕ} (lam : Fin t → ℂ) (i : Fin t) (m : ℕ) :
    (polyY lam i ^ m).natDegree = m := by
  rw [Polynomial.natDegree_pow]
  have h1 : (polyY lam i).natDegree = 1 := by
    simp [polyY]
  rw [h1, mul_one]

private lemma natDegree_polyE_le {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ) (i : Fin t) :
    (polyE d lam i).natDegree ≤ (∑ j : Fin t, d j) - d i := by
  have hdeg : (polyE d lam i).natDegree = ∑ j ∈ Finset.univ.erase i, d j := by
    unfold polyE
    rw [Polynomial.natDegree_prod (Finset.univ.erase i)
      (fun j => (polyY lam j) ^ (d j))
      (fun j _ => pow_ne_zero _ (Polynomial.monic_X_sub_C (lam j)).ne_zero)]
    exact Finset.sum_congr rfl (fun j _ => natDegree_polyY_pow lam j (d j))
  rw [hdeg]
  have hsum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
  omega

/-- 若 `∑_{k<d} a_k (X - λ)^{d-1-k} = 0`，则所有 `a_k = 0`。 -/
private lemma poly_coeff_eq_zero_of_sum_C_mul_pow_sub_eq_zero {d : ℕ} (lam : ℂ)
    (a : Fin d → ℂ)
    (h : ∑ k : Fin d,
      Polynomial.C (a k) * (Polynomial.X - Polynomial.C lam) ^ (d - 1 - k.val) = 0) :
    ∀ k, a k = 0 := by
  let g : Polynomial ℂ := ∑ k : Fin d, Polynomial.C (a k) * Polynomial.X ^ (d - 1 - k.val)
  have hcomp : (∑ k : Fin d,
      Polynomial.C (a k) * (Polynomial.X - Polynomial.C lam) ^ (d - 1 - k.val)).comp
      (Polynomial.X + Polynomial.C lam) = g := by
    simp only [g, Polynomial.comp_eq_aeval, map_sum, map_mul, map_pow, Polynomial.aeval_C]
    apply Finset.sum_congr rfl
    intro k _
    simp
  have hg : g = 0 := by
    rw [← hcomp, h, Polynomial.zero_comp]
  intro k
  have hcoeff : g.coeff (d - 1 - k.val) = a k := by
    simp only [g]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne
      have hb : d - 1 - k.val ≠ d - 1 - b.val := by
        intro he
        apply hne
        apply Fin.ext
        have hk := k.isLt
        have hb' := b.isLt
        omega
      simp [hb]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  rw [← hcoeff, hg]
  simp

/-- 块内前驱下标：`k ↦ k - 1`（`k = 0` 时仍为 `0`，但调用处有 `0 < k` 条件）。 -/
private def prevIdx {m : ℕ} (k : Fin m) : Fin m :=
  ⟨k.val - 1, by have := k.isLt; omega⟩

/-- 块内一步：在 `Y_i^m E_i` 对应的向量上，`C` 作用等于 `λ_i` 倍加上
`Y_i^{m+1} E_i` 对应的向量。 -/
private lemma aeval_polyE_pow_action {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ)
    (c : Fin (∑ i, d i) → ℂ) (i : Fin t) (m : ℕ) :
    comp (∑ i, d i) c *ᵥ
        ((Polynomial.aeval (comp (∑ i, d i) c)
            (polyE d lam i * polyY lam i ^ m)) *ᵥ stdBasis (∑ i, d i) 0)
      = (Polynomial.aeval (comp (∑ i, d i) c)
            (polyE d lam i * polyY lam i ^ (m + 1))) *ᵥ stdBasis (∑ i, d i) 0
        + (lam i) • ((Polynomial.aeval (comp (∑ i, d i) c)
            (polyE d lam i * polyY lam i ^ m)) *ᵥ stdBasis (∑ i, d i) 0) := by
  let D : ℕ := ∑ i, d i
  let C : Matrix (Fin D) (Fin D) ℂ := comp D c
  let e0 : Fin D → ℂ := stdBasis D 0
  change C *ᵥ ((Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)) *ᵥ e0)
      = (Polynomial.aeval C (polyE d lam i * polyY lam i ^ (m + 1))) *ᵥ e0
        + (lam i) • ((Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)) *ᵥ e0)
  have hmul : C * Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)
      = Polynomial.aeval C (Polynomial.X * (polyE d lam i * polyY lam i ^ m)) := by
    rw [show Polynomial.aeval C (Polynomial.X * (polyE d lam i * polyY lam i ^ m))
        = Polynomial.aeval C Polynomial.X * Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)
        from Polynomial.aeval_mul (p := Polynomial.X)
          (q := polyE d lam i * polyY lam i ^ m) C]
    rw [Polynomial.aeval_X]
  have hpoly : Polynomial.X * (polyE d lam i * polyY lam i ^ m) =
      polyE d lam i * polyY lam i ^ (m + 1)
        + Polynomial.C (lam i) * (polyE d lam i * polyY lam i ^ m) := by
    calc Polynomial.X * (polyE d lam i * polyY lam i ^ m)
        = (polyY lam i + Polynomial.C (lam i)) * (polyE d lam i * polyY lam i ^ m) := by
            rw [polyY_add_C]
      _ = polyE d lam i * polyY lam i ^ (m + 1)
            + Polynomial.C (lam i) * (polyE d lam i * polyY lam i ^ m) := by
            rw [pow_succ]; ring
  have haeval : Polynomial.aeval C (Polynomial.X * (polyE d lam i * polyY lam i ^ m))
      = Polynomial.aeval C (polyE d lam i * polyY lam i ^ (m + 1))
        + (lam i) • Polynomial.aeval C (polyE d lam i * polyY lam i ^ m) := by
    rw [hpoly, map_add]
    congr 1
    conv_lhs =>
      rw [Polynomial.aeval_mul (p := Polynomial.C (lam i))
        (q := polyE d lam i * polyY lam i ^ m) C]
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  calc C *ᵥ ((Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)) *ᵥ e0)
      = (C * Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)) *ᵥ e0 := by
          rw [Matrix.mulVec_mulVec]
    _ = (Polynomial.aeval C (Polynomial.X * (polyE d lam i * polyY lam i ^ m))) *ᵥ e0 := by
          rw [hmul]
    _ = (Polynomial.aeval C (polyE d lam i * polyY lam i ^ (m + 1))
          + (lam i) • Polynomial.aeval C (polyE d lam i * polyY lam i ^ m)) *ᵥ e0 := by
          rw [haeval]
    _ = Polynomial.aeval C (polyE d lam i * polyY lam i ^ (m + 1)) *ᵥ e0
          + (lam i) • (Polynomial.aeval C (polyE d lam i * polyY lam i ^ m) *ᵥ e0) := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Jordan 链向量 `w_{i,k} := E_i(C) (C - λ_i)^{d_i - 1 - k} e_0`。 -/
private noncomputable def chainVec {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ)
    (c : Fin (∑ i, d i) → ℂ) (i : Fin t) (k : Fin (d i)) : Fin (∑ i, d i) → ℂ :=
  (Polynomial.aeval (comp (∑ i, d i) c)
      (polyE d lam i * polyY lam i ^ (d i - 1 - k.val))) *ᵥ stdBasis (∑ i, d i) 0

/-- 链关系：`C w_{i,k} = λ_i w_{i,k} + w_{i,k-1}`（`k = 0` 时末项为 `0`）。 -/
private lemma chainVec_action {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i, 0 < d i) (lam : Fin t → ℂ)
    (c : Fin (∑ i, d i) → ℂ)
    (hp : polyP (∑ i, d i) c = ∏ i : Fin t, (polyY lam i) ^ (d i))
    (i : Fin t) (k : Fin (d i)) :
    comp (∑ i, d i) c *ᵥ chainVec d lam c i k
      = (lam i) • chainVec d lam c i k
        + (if 0 < k.val then chainVec d lam c i (prevIdx k) else 0) := by
  have hDpos : 0 < ∑ j : Fin t, d j := by
    have h := hd i
    have hle : d i ≤ ∑ j : Fin t, d j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    omega
  let n : ℕ := d i - 1 - k.val
  have hcv : chainVec d lam c i k =
      (Polynomial.aeval (comp (∑ i, d i) c)
        (polyE d lam i * polyY lam i ^ n)) *ᵥ stdBasis (∑ i, d i) 0 := rfl
  rw [hcv]
  rw [aeval_polyE_pow_action d lam c i n]
  have hA : (Polynomial.aeval (comp (∑ i, d i) c)
        (polyE d lam i * polyY lam i ^ (n + 1))) *ᵥ stdBasis (∑ i, d i) 0
      = if 0 < k.val then chainVec d lam c i (prevIdx k) else 0 := by
    by_cases hk : 0 < k.val
    · rw [ite_eq_left hk]
      have hexp : n + 1 = d i - 1 - (prevIdx k).val := by
        simp only [n, prevIdx]
        have hdi := hd i
        have hki := k.isLt
        omega
      rw [hexp]
      rfl
    · rw [ite_eq_right hk]
      have hexp : n + 1 = d i := by
        simp only [n]
        have hdi := hd i
        have hki := k.isLt
        rw [show k.val = 0 from by omega]
        omega
      rw [hexp]
      have hEp : polyE d lam i * polyY lam i ^ (d i) = polyP (∑ j : Fin t, d j) c := by
        rw [polyE_mul_pow, ← hp]
      rw [hEp]
      exact polyP_aeval_mulVec_stdBasis_zero hDpos c
  rw [hA, add_comm]

/-- 关键引理：`chainVec` 给出的 `D = ∑ d_i` 个向量线性无关。 -/
private lemma chainVec_linearIndependent {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i, 0 < d i)
    (lam : Fin t → ℂ) (hlam : ∀ i j, i ≠ j → lam i ≠ lam j)
    (c : Fin (∑ i, d i) → ℂ) (hD : 0 < ∑ i, d i) :
    LinearIndependent ℂ
      (fun b : (Σ i : Fin t, Fin (d i)) => chainVec d lam c b.1 b.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let f : Fin t → Polynomial ℂ := fun i =>
    ∑ k : Fin (d i), Polynomial.C (a ⟨i, k⟩) * polyY lam i ^ (d i - 1 - k.val)
  let r : Polynomial ℂ := ∑ i : Fin t, polyE d lam i * f i
  have hf_deg : ∀ i : Fin t, (f i).natDegree ≤ d i - 1 := by
    intro i
    have hterm : ∀ k : Fin (d i),
        (Polynomial.C (a ⟨i, k⟩) * polyY lam i ^ (d i - 1 - k.val)).natDegree ≤ d i - 1 := by
      intro k
      by_cases ha' : a ⟨i, k⟩ = 0
      · rw [ha', Polynomial.C_0, zero_mul, Polynomial.natDegree_zero]
        have := k.isLt
        omega
      · rw [Polynomial.natDegree_C_mul ha', natDegree_polyY_pow]
        have := k.isLt
        omega
    have hfold : Finset.fold max 0 (Polynomial.natDegree ∘
        fun k : Fin (d i) => Polynomial.C (a ⟨i, k⟩) * polyY lam i ^ (d i - 1 - k.val))
        Finset.univ ≤ d i - 1 := by
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun k _ => hterm k⟩
    have h := Polynomial.natDegree_sum_le (Finset.univ : Finset (Fin (d i)))
      (fun k => Polynomial.C (a ⟨i, k⟩) * polyY lam i ^ (d i - 1 - k.val))
    have h' := le_trans h hfold
    simpa only [f] using h'
  have h_eval : Polynomial.aeval (comp (∑ i, d i) c) r
      = ∑ i : Fin t, ∑ k : Fin (d i),
          (a ⟨i, k⟩) • Polynomial.aeval (comp (∑ i, d i) c)
            (polyE d lam i * polyY lam i ^ (d i - 1 - k.val)) := by
    simp only [r]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs =>
      rw [Polynomial.aeval_mul (p := polyE d lam i) (q := f i) (comp (∑ i, d i) c)]
    simp only [f]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    conv_lhs =>
      rw [Polynomial.aeval_mul (p := Polynomial.C (a ⟨i, k⟩))
        (q := polyY lam i ^ (d i - 1 - k.val)) (comp (∑ i, d i) c)]
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, ← Polynomial.aeval_mul]
  have h_apply : Polynomial.aeval (comp (∑ i, d i) c) r *ᵥ stdBasis (∑ i, d i) 0
      = ∑ b : (Σ i : Fin t, Fin (d i)), (a b) • chainVec d lam c b.1 b.2 := by
    rw [h_eval]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    have hR : (∑ b : (Σ i : Fin t, Fin (d i)), (a b) • chainVec d lam c b.1 b.2)
        = ∑ i : Fin t, ∑ k : Fin (d i), (a ⟨i, k⟩) • chainVec d lam c i k :=
      Fintype.sum_sigma
        (fun b : (Σ i : Fin t, Fin (d i)) => (a b) • chainVec d lam c b.1 b.2)
    rw [hR]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rfl
  have hterm_deg : ∀ i : Fin t,
      (polyE d lam i * f i).natDegree ≤ (∑ j : Fin t, d j) - 1 := by
    intro i
    have h1 : (polyE d lam i * f i).natDegree ≤
        (polyE d lam i).natDegree + (f i).natDegree := Polynomial.natDegree_mul_le
    have h2 := hf_deg i
    have h3 := natDegree_polyE_le d lam i
    have hle : d i ≤ ∑ j : Fin t, d j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    have hdi := hd i
    omega
  have hdeg_r : r.natDegree ≤ (∑ j : Fin t, d j) - 1 := by
    have hfold : Finset.fold max 0 (Polynomial.natDegree ∘
        fun i : Fin t => polyE d lam i * f i) Finset.univ ≤ (∑ j : Fin t, d j) - 1 := by
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun i _ => hterm_deg i⟩
    have h := Polynomial.natDegree_sum_le (Finset.univ : Finset (Fin t))
      (fun i => polyE d lam i * f i)
    have h' := le_trans h hfold
    simpa only [r] using h'
  have hr0 : r = 0 := by
    apply eq_zero_of_aeval_mulVec_stdBasis_zero hD c r hdeg_r
    rw [h_apply, ha]
  have hfi : ∀ i : Fin t, f i = 0 := by
    intro i
    have hsum0 : polyE d lam i * f i + ∑ j ∈ Finset.univ.erase i, polyE d lam j * f j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => polyE d lam j * f j) (Finset.mem_univ i)]
      exact hr0
    have hsumdiv : (polyY lam i) ^ (d i) ∣ ∑ j ∈ Finset.univ.erase i, polyE d lam j * f j := by
      apply Finset.dvd_sum
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hi_mem : i ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩
      have hdvdE : (polyY lam i) ^ (d i) ∣ polyE d lam j :=
        Finset.dvd_prod_of_mem (fun l : Fin t => (polyY lam l) ^ (d l)) hi_mem
      exact dvd_mul_of_dvd_left hdvdE (f j)
    have hdiv : (polyY lam i) ^ (d i) ∣ polyE d lam i * f i := by
      have heq : polyE d lam i * f i =
          -(∑ j ∈ Finset.univ.erase i, polyE d lam j * f j) :=
        eq_neg_of_add_eq_zero_left hsum0
      rw [heq]
      exact dvd_neg.mpr hsumdiv
    have hcop : IsCoprime ((polyY lam i) ^ (d i)) (polyE d lam i) := by
      have hc1 : IsCoprime (polyY lam i) (polyE d lam i) := by
        rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ
          (polyY lam i) (polyE d lam i)]
        intro x
        by_cases hx : x = lam i
        · subst hx
          right
          have hE : Polynomial.aeval (lam i) (polyE d lam i)
              = ∏ j ∈ Finset.univ.erase i, (lam i - lam j) ^ (d j) := by
            simp [polyE, polyY]
          rw [hE]
          apply Finset.prod_ne_zero_iff.mpr
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact pow_ne_zero _ (sub_ne_zero.mpr (hlam i j (Ne.symm hji)))
        · left
          simp [polyY, sub_ne_zero.mpr hx]
      exact hc1.pow_left
    have hdvd_f : (polyY lam i) ^ (d i) ∣ f i :=
      hcop.dvd_of_dvd_mul_left hdiv
    have hdeg_f : (f i).natDegree < d i := by
      have h2 := hf_deg i
      have hdi := hd i
      omega
    have hfi0 : f i = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd_f
      rw [natDegree_polyY_pow]
      exact hdeg_f
    exact hfi0
  intro b
  have hfi0 := hfi b.1
  have hcoeff := poly_coeff_eq_zero_of_sum_C_mul_pow_sub_eq_zero (lam b.1)
    (fun k => a ⟨b.1, k⟩) (by simpa only [f, polyY] using hfi0)
  exact hcoeff b.2

/-- 固定 `i, k` 时 Jordan 块的列求和公式：
`∑_{k'} v_{k'} J_{k',k} = λ v_k + v_{k-1}`（`k = 0` 时第二项为 `0`）。 -/
private lemma sum_jordanBlock_col {m : ℕ} (lam : ℂ) (v : Fin m → ℂ) (k : Fin m) :
    ∑ k' : Fin m, v k' * (if k'.val = k.val then lam else if k'.val + 1 = k.val then 1 else 0)
      = lam * v k + (if 0 < k.val then v (prevIdx k) else 0) := by
  by_cases hk : 0 < k.val
  · rw [ite_eq_left hk]
    have hne : prevIdx k ≠ k := by
      intro h
      have hval := congrArg Fin.val h
      simp only [prevIdx] at hval
      omega
    have hneval : (prevIdx k).val ≠ k.val := fun h => hne (Fin.ext h)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k' : Fin m => v k' *
        (if k'.val = k.val then lam else if k'.val + 1 = k.val then 1 else 0))
      (Finset.mem_univ k)
    rw [← hsplit]
    have hfk : v k * (if k.val = k.val then lam else if k.val + 1 = k.val then 1 else 0) =
        v k * lam := by
      rw [ite_eq_left (rfl : k.val = k.val)]
    rw [hfk]
    have herase : ∑ k' ∈ Finset.univ.erase k,
        v k' * (if k'.val = k.val then lam else if k'.val + 1 = k.val then 1 else 0) =
        v (prevIdx k) := by
      rw [Finset.sum_eq_single (prevIdx k)]
      · have h2 : (prevIdx k).val + 1 = k.val := by
          simp only [prevIdx]
          omega
        rw [ite_eq_right hneval, ite_eq_left h2, mul_one]
      · intro b hb hbne
        have hbk : b ≠ k := (Finset.mem_erase.mp hb).1
        have hbval : b.val ≠ k.val := fun h => hbk (Fin.ext h)
        have hval : b.val + 1 ≠ k.val := by
          intro h
          apply hbne
          apply Fin.ext
          simp only [prevIdx]
          omega
        rw [ite_eq_right hbval, ite_eq_right hval, mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_erase]
        exact ⟨hne, Finset.mem_univ _⟩
    rw [herase, mul_comm (v k) lam]
  · rw [ite_eq_right hk]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left (rfl : k.val = k.val), add_zero, mul_comm (v k) lam]
    · intro b _ hne
      have hbval : b.val ≠ k.val := fun h => hne (Fin.ext h)
      have h2 : b.val + 1 ≠ k.val := by
        have hk0 : k.val = 0 := by omega
        omega
      rw [ite_eq_right hbval, ite_eq_right h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot

/-- `jordanForm` 的矩阵元公式。 -/
private lemma jordanForm_apply {t : ℕ} (d : Fin t → ℕ) (lam : Fin t → ℂ)
    (i i' : Fin t) (k : Fin (d i)) (k' : Fin (d i')) :
    jordanForm t d lam (finSigmaFinEquiv ⟨i', k'⟩) (finSigmaFinEquiv ⟨i, k⟩)
      = if i' = i then
          (if k'.val = k.val then lam i else if k'.val + 1 = k.val then 1 else 0) else 0 := by
  unfold jordanForm
  rw [Matrix.reindex_apply]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  by_cases h : i' = i
  · subst i'
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [jordanBlock, Fin.ext_iff]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]

/-- 第 8-4 题：一般友矩阵的 Jordan 标准形。 -/
theorem p8_4 : p8_4_stmt := by
  intro t ht d hd lam hlam c hp
  have hD : 0 < ∑ i : Fin t, d i := by
    have hpos := hd ⟨0, ht⟩
    have hle : d ⟨0, ht⟩ ≤ ∑ i : Fin t, d i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ _)
    omega
  let P : Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) ℂ := fun r c' =>
    chainVec d lam c ((finSigmaFinEquiv (m := t) (n := d)).symm c').1
      ((finSigmaFinEquiv (m := t) (n := d)).symm c').2 r
  have hPcol : ∀ b : (Σ i : Fin t, Fin (d i)),
      P.col ((finSigmaFinEquiv (m := t) (n := d)) b) = chainVec d lam c b.1 b.2 := by
    intro b
    funext r
    rw [Matrix.col_apply]
    dsimp only [P]
    rw [Equiv.symm_apply_apply]
  have hCP : comp (∑ i, d i) c * P = P * jordanForm t d lam := by
    ext r c'
    let b : (Σ i : Fin t, Fin (d i)) := (finSigmaFinEquiv (m := t) (n := d)).symm c'
    have hc' : (finSigmaFinEquiv (m := t) (n := d)) b = c' :=
      (finSigmaFinEquiv (m := t) (n := d)).apply_symm_apply c'
    rw [← hc']
    have hL : (comp (∑ i, d i) c * P) r ((finSigmaFinEquiv (m := t) (n := d)) b)
        = (comp (∑ i, d i) c *ᵥ chainVec d lam c b.1 b.2) r := by
      rw [Matrix.mul_apply, Matrix.mulVec_apply, Matrix.row, dotProduct]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [P]
      rw [Equiv.symm_apply_apply]
    have hR : (P * jordanForm t d lam) r ((finSigmaFinEquiv (m := t) (n := d)) b)
        = (lam b.1) * chainVec d lam c b.1 b.2 r
          + (if 0 < b.2.val then chainVec d lam c b.1 (prevIdx b.2) r else 0) := by
      have hsum : (∑ l : Fin (∑ i, d i),
            P r l * jordanForm t d lam l ((finSigmaFinEquiv (m := t) (n := d)) b))
          = ∑ i' : Fin t, ∑ k' : Fin (d i'), P r (finSigmaFinEquiv ⟨i', k'⟩) *
              jordanForm t d lam (finSigmaFinEquiv ⟨i', k'⟩)
                ((finSigmaFinEquiv (m := t) (n := d)) b) := by
        rw [← Equiv.sum_comp (finSigmaFinEquiv (m := t) (n := d))
          (fun l : Fin (∑ i, d i) => P r l *
            jordanForm t d lam l ((finSigmaFinEquiv (m := t) (n := d)) b))]
        exact Fintype.sum_sigma
          (fun b' : (Σ i : Fin t, Fin (d i)) => P r (finSigmaFinEquiv b') *
            jordanForm t d lam (finSigmaFinEquiv b')
              ((finSigmaFinEquiv (m := t) (n := d)) b))
      have hinner : ∀ i' : Fin t,
          ∑ k' : Fin (d i'), P r (finSigmaFinEquiv ⟨i', k'⟩) *
              jordanForm t d lam (finSigmaFinEquiv ⟨i', k'⟩)
                ((finSigmaFinEquiv (m := t) (n := d)) b)
            = if i' = b.1 then
                ∑ k' : Fin (d b.1), chainVec d lam c b.1 k' r *
                  (if k'.val = b.2.val then lam b.1
                    else if k'.val + 1 = b.2.val then 1 else 0)
              else 0 := by
        intro i'
        by_cases hi : i' = b.1
        · subst i'
          rw [ite_eq_left (rfl : b.1 = b.1)]
          apply Finset.sum_congr rfl
          intro k' _
          dsimp only [P]
          rw [Equiv.symm_apply_apply]
          rw [jordanForm_apply d lam b.1 b.1 b.2 k']
          simp
        · rw [ite_eq_right hi]
          apply Finset.sum_eq_zero
          intro k' _
          dsimp only [P]
          rw [Equiv.symm_apply_apply]
          rw [jordanForm_apply d lam b.1 i' b.2 k']
          simp [hi]
      have houter : (∑ i' : Fin t, ∑ k' : Fin (d i'),
            P r (finSigmaFinEquiv ⟨i', k'⟩) *
              jordanForm t d lam (finSigmaFinEquiv ⟨i', k'⟩)
                ((finSigmaFinEquiv (m := t) (n := d)) b))
          = ∑ k' : Fin (d b.1), chainVec d lam c b.1 k' r *
              (if k'.val = b.2.val then lam b.1
                else if k'.val + 1 = b.2.val then 1 else 0) := by
        rw [Finset.sum_congr rfl (fun i' _ => hinner i')]
        rw [Finset.sum_eq_single b.1]
        · simp
        · intro i' _ hi'
          simp [hi']
        · intro hnot
          exact absurd (Finset.mem_univ b.1) hnot
      calc (P * jordanForm t d lam) r ((finSigmaFinEquiv (m := t) (n := d)) b)
          = ∑ l : Fin (∑ i, d i), P r l *
              jordanForm t d lam l ((finSigmaFinEquiv (m := t) (n := d)) b) :=
              Matrix.mul_apply
        _ = ∑ i' : Fin t, ∑ k' : Fin (d i'), P r (finSigmaFinEquiv ⟨i', k'⟩) *
              jordanForm t d lam (finSigmaFinEquiv ⟨i', k'⟩)
                ((finSigmaFinEquiv (m := t) (n := d)) b) := hsum
        _ = ∑ k' : Fin (d b.1), chainVec d lam c b.1 k' r *
              (if k'.val = b.2.val then lam b.1
                else if k'.val + 1 = b.2.val then 1 else 0) := houter
        _ = (lam b.1) * chainVec d lam c b.1 b.2 r
              + (if 0 < b.2.val then chainVec d lam c b.1 (prevIdx b.2) r else 0) :=
              sum_jordanBlock_col (lam b.1) (fun k' => chainVec d lam c b.1 k' r) b.2
    rw [hL, hR, chainVec_action d hd lam c hp b.1 b.2]
    by_cases hk : 0 < b.2.val
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
  have hli : LinearIndependent ℂ P.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∑ b : (Σ i : Fin t, Fin (d i)),
        g ((finSigmaFinEquiv (m := t) (n := d)) b) • chainVec d lam c b.1 b.2 = 0 := by
      rw [← hg]
      rw [← Equiv.sum_comp (finSigmaFinEquiv (m := t) (n := d))
        (fun l : Fin (∑ i, d i) => g l • P.col l)]
      apply Finset.sum_congr rfl
      intro b _
      rw [hPcol b]
    have hgb : ∀ b : (Σ i : Fin t, Fin (d i)),
        g ((finSigmaFinEquiv (m := t) (n := d)) b) = 0 :=
      (Fintype.linearIndependent_iff.mp (chainVec_linearIndependent d hd lam hlam c hD))
        (fun b => g ((finSigmaFinEquiv (m := t) (n := d)) b)) hsum
    intro l
    have h := hgb ((finSigmaFinEquiv (m := t) (n := d)).symm l)
    rwa [(finSigmaFinEquiv (m := t) (n := d)).apply_symm_apply l] at h
  have hPunit : IsUnit P.det := by
    have hns : P.Nonsingular := Matrix.Nonsingular.of_linearIndependent_col hli
    exact isUnit_iff_ne_zero.mpr ((Matrix.nonsingular_iff_det_ne_zero).mp hns)
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  refine ⟨P, hPunit, ?_⟩
  calc comp (∑ i, d i) c
      = comp (∑ i, d i) c * 1 := by rw [mul_one]
    _ = comp (∑ i, d i) c * (P * P⁻¹) := by rw [hPP]
    _ = (comp (∑ i, d i) c * P) * P⁻¹ := by rw [mul_assoc]
    _ = (P * jordanForm t d lam) * P⁻¹ := by rw [hCP]
    _ = P * jordanForm t d lam * P⁻¹ := rfl

end

end awesome_exams.ma111.final.y2024_spring.p8_4
