module

public import awesome_exams.ma111.midterm.y2020_spring.p8.statement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p8

open Polynomial

public section

/-! # 2020 春 高等代数 II 期中 第 8 题：解答

本文件证明 8-1 至 8-5 五个小问，并给出整题命题 `p8`。
-/

/-- 第 8-1 题：`CA A` 就是 `CSet A` 对应的线性子空间。 -/
theorem p8_1 : p8_1_stmt := by
  intro n A
  exact ⟨CA A, rfl⟩

/-- `A` 与 `A` 的多项式 `aeval A p` 可交换。 -/
private lemma commute_aeval_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ) :
    Commute A (Polynomial.aeval A p) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right (Finset.range (p.natDegree + 1)) _ A
    (fun i _ => (Commute.self_pow A i).smul_right (p.coeff i))

/-- 第 8-2 题：`dim C_A ≥ deg minpoly(A)`（按答案修正为 `≥`）。 -/
theorem p8_2 : p8_2_stmt := by
  intro n A
  set m := (minpoly ℂ A).natDegree with hm
  let g : Polynomial.degreeLT ℂ m →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Polynomial.aeval A).toLinearMap.comp (Polynomial.degreeLT ℂ m).subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : (Polynomial.aeval A) x.1 = 0 := by
      simpa [g] using hx
    by_contra hxne
    have hxne' : x.1 ≠ 0 := fun h => hxne (Subtype.ext h)
    have hmem : x.1.degree < (m : WithBot ℕ) := Polynomial.mem_degreeLT.mp x.2
    have hlt : x.1.natDegree < m := (Polynomial.natDegree_lt_iff_degree_lt hxne').mpr hmem
    have hmin : minpoly ℂ A ∣ x.1 := minpoly.dvd ℂ A hx'
    have hle : (minpoly ℂ A).natDegree ≤ x.1.natDegree :=
      Polynomial.natDegree_le_of_dvd hmin hxne'
    exact hlt.not_ge hle
  have hmem : ∀ x : Polynomial.degreeLT ℂ m, g x ∈ CA A := by
    intro x
    change A * Polynomial.aeval A x.1 = Polynomial.aeval A x.1 * A
    exact (commute_aeval_self A x.1).eq
  let g' : Polynomial.degreeLT ℂ m →ₗ[ℂ] CA A := g.codRestrict (CA A) hmem
  have hg' : Function.Injective g' := by
    intro x y hxy
    apply hg
    have := congrArg Subtype.val hxy
    simpa [g', g] using this
  have hfin : Module.finrank ℂ (Polynomial.degreeLT ℂ m) ≤ Module.finrank ℂ (CA A) :=
    LinearMap.finrank_le_finrank_of_injective hg'
  have hdeg : Module.finrank ℂ (Polynomial.degreeLT ℂ m) = m := by
    rw [(Polynomial.degreeLTEquiv ℂ m).finrank_eq, Module.finrank_fin_fun]
  exact hdeg ▸ hfin


open scoped Matrix

/-- 共轭线性变换 $X \mapsto P^{-1} X P$（$P$ 可逆）作为矩阵空间的线性等价。 -/
private noncomputable def conjLinearEquiv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : IsUnit P.det) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := P⁻¹ * X * P
  invFun Y := P * Y * P⁻¹
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv X := by
    change P * (P⁻¹ * X * P) * P⁻¹ = X
    have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have h1 : P * (P⁻¹ * X * P) * P⁻¹ = (P * P⁻¹) * X * (P * P⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPP]
    simp only [Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    change P⁻¹ * (P * Y * P⁻¹) * P = Y
    have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    have h1 : P⁻¹ * (P * Y * P⁻¹) * P = (P⁻¹ * P) * Y * (P⁻¹ * P) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hP'P]
    simp only [Matrix.one_mul, Matrix.mul_one]

/-- 共轭保持交换关系：`P⁻¹ * X * P` 与 `P⁻¹ * A * P` 可交换当且仅当 `X` 与 `A` 可交换。 -/
private lemma conj_mem_iff {n : ℕ} (P A X : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det) :
    P⁻¹ * X * P ∈ CSet (P⁻¹ * A * P) ↔ X ∈ CSet A := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hL : (P⁻¹ * A * P) * (P⁻¹ * X * P) = P⁻¹ * (A * X) * P := by
    have h1 : (P⁻¹ * A * P) * (P⁻¹ * X * P) = (P⁻¹ * A) * (P * P⁻¹) * (X * P) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPP]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hR : (P⁻¹ * X * P) * (P⁻¹ * A * P) = P⁻¹ * (X * A) * P := by
    have h1 : (P⁻¹ * X * P) * (P⁻¹ * A * P) = (P⁻¹ * X) * (P * P⁻¹) * (A * P) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPP]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hc1 : P * (P⁻¹ * (A * X) * P) * P⁻¹ = A * X := by
    have h1 : P * (P⁻¹ * (A * X) * P) * P⁻¹ = (P * P⁻¹) * (A * X) * (P * P⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPP]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hc2 : P * (P⁻¹ * (X * A) * P) * P⁻¹ = X * A := by
    have h1 : P * (P⁻¹ * (X * A) * P) * P⁻¹ = (P * P⁻¹) * (X * A) * (P * P⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPP]
    simp only [Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    have h' := congrArg (fun M => P * M * P⁻¹) h
    rw [hL, hR, hc1, hc2] at h'
    exact h'
  · intro h
    change A * X = X * A at h
    change (P⁻¹ * A * P) * (P⁻¹ * X * P) = (P⁻¹ * X * P) * (P⁻¹ * A * P)
    rw [hL, hR, h]

/-- 第 8-3 题（答案实质结论）：相似矩阵的共轭变换给出 $C_A$ 到 $C_{A'}$ 的可逆线性变换。 -/
theorem p8_3 : p8_3_stmt := by
  intro n A A' h
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨conjLinearEquiv P hP, ?_⟩
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (conj_mem_iff P A X hP).mpr hX
  · intro hY
    refine ⟨(conjLinearEquiv P hP).symm Y, ?_, (conjLinearEquiv P hP).apply_symm_apply Y⟩
    apply (conj_mem_iff P A ((conjLinearEquiv P hP).symm Y) hP).mp
    change (conjLinearEquiv P hP) ((conjLinearEquiv P hP).symm Y) ∈ CSet (P⁻¹ * A * P)
    rw [(conjLinearEquiv P hP).apply_symm_apply Y]
    exact hY

/-- 相似矩阵的中心化子空间维数相等（8-3 的推论）。 -/
private lemma finrank_CA_eq_of_similar {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℂ}
    (h : AreSimilar A A') :
    Module.finrank ℂ (CA A) = Module.finrank ℂ (CA A') := by
  obtain ⟨P, hP, rfl⟩ := h
  let T := conjLinearEquiv P hP
  let f : CA A →ₗ[ℂ] CA (P⁻¹ * A * P) :=
    { toFun := fun X =>
        ⟨T (X : Matrix (Fin n) (Fin n) ℂ),
          (conj_mem_iff P A (X : Matrix (Fin n) (Fin n) ℂ) hP).mpr X.2⟩
      map_add' := by
        intro X Y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c X
        apply Subtype.ext
        simp }
  let g : CA (P⁻¹ * A * P) →ₗ[ℂ] CA A :=
    { toFun := fun Y =>
        ⟨T.symm (Y : Matrix (Fin n) (Fin n) ℂ), by
          apply (conj_mem_iff P A (T.symm (Y : Matrix (Fin n) (Fin n) ℂ)) hP).mp
          change T (T.symm (Y : Matrix (Fin n) (Fin n) ℂ)) ∈ CSet (P⁻¹ * A * P)
          rw [T.apply_symm_apply (Y : Matrix (Fin n) (Fin n) ℂ)]
          exact Y.2⟩
      map_add' := by
        intro X Y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c X
        apply Subtype.ext
        simp }
  have hleft : ∀ X : CA A, g (f X) = X := by
    intro X
    apply Subtype.ext
    change T.symm (T (X : Matrix (Fin n) (Fin n) ℂ)) = (X : Matrix (Fin n) (Fin n) ℂ)
    exact T.symm_apply_apply (X : Matrix (Fin n) (Fin n) ℂ)
  have hright : ∀ Y : CA (P⁻¹ * A * P), f (g Y) = Y := by
    intro Y
    apply Subtype.ext
    change T (T.symm (Y : Matrix (Fin n) (Fin n) ℂ)) = (Y : Matrix (Fin n) (Fin n) ℂ)
    exact T.apply_symm_apply (Y : Matrix (Fin n) (Fin n) ℂ)
  have hinj : Function.Injective f := by
    intro X Y hXY
    have h := congrArg g hXY
    rw [hleft, hleft] at h
    exact h
  have hsurj : Function.Surjective f := fun Y => ⟨g Y, hright Y⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq

/-- 严格上三角移位矩阵 $N$：`N i j = 1` 当 `i.val + 1 = j.val`，否则为 `0`。 -/
private def shiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- Jordan 块分解：$J_n(\lambda) = \lambda I + N$。 -/
private lemma jordanBlock_eq (n : ℕ) (lam : ℂ) :
    jordanBlock n lam = lam • (1 : Matrix (Fin n) (Fin n) ℂ) + shiftMat n := by
  ext i j
  simp only [jordanBlock, shiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- 与 Jordan 块可交换等价于与移位矩阵可交换（集合版本）。 -/
private lemma CSet_jordanBlock_eq_shift (n : ℕ) (lam : ℂ) :
    CSet (jordanBlock n lam) = CSet (shiftMat n) := by
  ext X
  change jordanBlock n lam * X = X * jordanBlock n lam ↔ shiftMat n * X = X * shiftMat n
  rw [jordanBlock_eq]
  constructor
  · intro h
    have h' := h
    rw [Matrix.add_mul, Matrix.mul_add] at h'
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h'
    exact add_left_cancel h'
  · intro h
    rw [Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    rw [h]

/-- 与 Jordan 块可交换等价于与移位矩阵可交换（子空间版本）。 -/
private lemma CA_jordanBlock_eq_shift (n : ℕ) (lam : ℂ) :
    CA (jordanBlock n lam) = CA (shiftMat n) := by
  ext X
  exact Set.ext_iff.mp (CSet_jordanBlock_eq_shift n lam) X

/-- `shiftMat` 的幂的矩阵元公式：`(N^k)_{i,j} = 1` 当 `i + k = j`，否则 `0`。 -/
private lemma shiftMat_pow_apply (n : ℕ) (k : ℕ) (i j : Fin n) :
    (shiftMat n ^ k) i j = if i.val + k = j.val then (1 : ℂ) else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hlt : i.val + 1 < n
    · rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
      · have hcoef : shiftMat n i (⟨i.val + 1, hlt⟩ : Fin n) = 1 := by
          simp [shiftMat]
        rw [hcoef, one_mul, ih]
        by_cases h2 : i.val + 1 + k = j.val
        · simp [h2, show i.val + (k + 1) = j.val by omega]
        · have h2' : i.val + (k + 1) ≠ j.val := by omega
          simp [h2, h2']
      · intro m _ hm
        have hne : i.val + 1 ≠ m.val := fun hh => hm (Fin.ext hh.symm)
        simp [shiftMat, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hi : i.val + 1 = n := by omega
      have hzero : ∑ m : Fin n, shiftMat n i m * (shiftMat n ^ k) m j = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : i.val + 1 ≠ m.val := by have := m.isLt; omega
        simp [shiftMat, hne]
      rw [hzero]
      have hne : i.val + (k + 1) ≠ j.val := by omega
      simp [hne]

/-- `(N * X)_{i,j}` 的矩阵元公式。 -/
private lemma shiftMat_mul_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (shiftMat n * X) i j = if h : i.val + 1 < n then X ⟨i.val + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · simp [shiftMat]
    · intro m _ hm
      have hne : i.val + 1 ≠ m.val := fun hh => hm (Fin.ext hh.symm)
      simp [shiftMat, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro m _
    have hne : i.val + 1 ≠ m.val := by have := m.isLt; omega
    simp [shiftMat, hne]

/-- `(X * N)_{i,j}` 的矩阵元公式。 -/
private lemma mul_shiftMat_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (X * shiftMat n) i j = if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < j.val
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
    · have hpred : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 = j.val := by simp; omega
      simp [shiftMat, hpred]
    · intro m _ hm
      have hne : m.val + 1 ≠ j.val := by
        intro hh
        apply hm
        apply Fin.ext
        simp only
        omega
      simp [shiftMat, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro m _
    have hne : m.val + 1 ≠ j.val := by omega
    simp [shiftMat, hne]

/-- 若 `X` 与 `N` 可交换且第一行为零，则 `X = 0`。 -/
private lemma eq_zero_of_commute_shiftMat_of_row_zero {m : ℕ}
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hcomm : shiftMat (m + 1) * X = X * shiftMat (m + 1))
    (hrow : ∀ j : Fin (m + 1), X 0 j = 0) : X = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have hrowAll : ∀ r : ℕ, ∀ (hr : r < m + 1) (j : Fin (m + 1)), X ⟨r, hr⟩ j = 0 := by
    intro r
    induction r with
    | zero =>
      intro hr j
      simpa using hrow j
    | succ r ih =>
      intro hr j
      have hr' : r < m + 1 := by omega
      have h := congrFun (congrFun hcomm (⟨r, hr'⟩ : Fin (m + 1))) j
      rw [shiftMat_mul_apply, mul_shiftMat_apply] at h
      by_cases hj : 0 < j.val
      · rw [dite_eq_left hr, dite_eq_left hj] at h
        rw [h]
        exact ih hr' ⟨j.val - 1, by omega⟩
      · rw [dite_eq_left hr, dite_eq_right hj] at h
        exact h
  simpa using hrowAll i.val i.isLt j

/-- 第 8-4 题：Jordan 块的中心化子维数等于阶数 `n`。 -/
theorem p8_4 : p8_4_stmt := by
  intro n lam
  rcases n with _ | m
  · have : Subsingleton (CA (jordanBlock 0 lam)) := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
  · -- 下界：`c ↦ ∑ c_k N^k` 给出 `Fin (m+1) → ℂ` 到 `C_A` 的单射
    let L : (Fin (m + 1) → ℂ) →ₗ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      { toFun := fun c => ∑ k : Fin (m + 1), c k • shiftMat (m + 1) ^ (k : ℕ)
        map_add' := by
          intro c d
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro a c
          change (∑ k : Fin (m + 1), (a • c) k • shiftMat (m + 1) ^ (k : ℕ)) =
            a • ∑ k : Fin (m + 1), c k • shiftMat (m + 1) ^ (k : ℕ)
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
    have hmemL : ∀ c : Fin (m + 1) → ℂ, L c ∈ CA (jordanBlock (m + 1) lam) := by
      intro c
      rw [CA_jordanBlock_eq_shift]
      change (∑ k : Fin (m + 1), c k • shiftMat (m + 1) ^ (k : ℕ)) ∈ CA (shiftMat (m + 1))
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      change shiftMat (m + 1) * shiftMat (m + 1) ^ (k : ℕ) =
        shiftMat (m + 1) ^ (k : ℕ) * shiftMat (m + 1)
      exact (Commute.self_pow (shiftMat (m + 1)) (k : ℕ)).eq
    let L' : (Fin (m + 1) → ℂ) →ₗ[ℂ] CA (jordanBlock (m + 1) lam) :=
      L.codRestrict (CA (jordanBlock (m + 1) lam)) hmemL
    have hLinj : Function.Injective L' := by
      intro c d hcd
      have hLcd : L c = L d := by
        have h := congrArg Subtype.val hcd
        simpa [L', L] using h
      funext k0
      have h := congrFun (congrFun hLcd 0) k0
      have hsum : ∀ (e : Fin (m + 1) → ℂ), L e 0 k0 = e k0 := by
        intro e
        change (∑ k : Fin (m + 1), e k • shiftMat (m + 1) ^ (k : ℕ)) 0 k0 = e k0
        rw [Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k0]
        · rw [shiftMat_pow_apply]
          simp
        · intro k _ hk
          rw [shiftMat_pow_apply]
          have hne : (k : ℕ) ≠ k0.val := fun hkk => hk (Fin.ext hkk)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [← hsum c, ← hsum d, h]
    have hlower : m + 1 ≤ Module.finrank ℂ (CA (jordanBlock (m + 1) lam)) := by
      have h := LinearMap.finrank_le_finrank_of_injective hLinj
      rwa [Module.finrank_fin_fun] at h
    -- 上界：取第一行给出 `C_A` 到 `Fin (m+1) → ℂ` 的单射
    let rowMap : CA (jordanBlock (m + 1) lam) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
      { toFun := fun X => fun k => (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 k
        map_add' := by
          intro X Y
          ext k
          simp
        map_smul' := by
          intro a X
          ext k
          simp }
    have hrowInj : Function.Injective rowMap := by
      intro X Y hXY
      apply Subtype.ext
      have hcommX : shiftMat (m + 1) * (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * shiftMat (m + 1) := by
        have hX : (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∈
            CSet (jordanBlock (m + 1) lam) := X.2
        rw [CSet_jordanBlock_eq_shift] at hX
        exact hX
      have hcommY : shiftMat (m + 1) * (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * shiftMat (m + 1) := by
        have hY : (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∈
            CSet (jordanBlock (m + 1) lam) := Y.2
        rw [CSet_jordanBlock_eq_shift] at hY
        exact hY
      have hcommD : shiftMat (m + 1) *
            ((X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
              (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) =
          ((X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
              (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) * shiftMat (m + 1) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hcommX, hcommY]
      have hrow0 : ∀ j : Fin (m + 1),
          ((X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
            (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) 0 j = 0 := by
        intro j
        have h := congrFun hXY j
        change (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 j =
          (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 j at h
        rw [Matrix.sub_apply, h, sub_self]
      have hzero := eq_zero_of_commute_shiftMat_of_row_zero _ hcommD hrow0
      exact sub_eq_zero.mp hzero
    have hupper : Module.finrank ℂ (CA (jordanBlock (m + 1) lam)) ≤ m + 1 := by
      have h := LinearMap.finrank_le_finrank_of_injective hrowInj
      rwa [Module.finrank_fin_fun] at h
    exact le_antisymm hupper hlower

private def blockMat {m : ℕ} (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun i j => Fin.cases (Fin.cases α (fun j' => u j') j)
    (fun i' => Fin.cases 0 (fun j' => Y i' j') j) i

private noncomputable def blockLinMap {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    (ℂ × (Fin m → ℂ) × CA B) →ₗ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ where
  toFun x := blockMat x.1 x.2.1 (x.2.2 : Matrix (Fin m) (Fin m) ℂ)
  map_add' x y := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [blockMat, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.add_apply]
  map_smul' a x := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [blockMat, Matrix.smul_apply]

private noncomputable def condMap {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    (ℂ × (Fin m → ℂ) × CA B) →ₗ[ℂ] (Fin m → ℂ) where
  toFun x := fun j => ∑ k : Fin m, x.2.1 k * B k j - a * x.2.1 j + x.1 * r j
    - ∑ k : Fin m, r k * (x.2.2 : Matrix (Fin m) (Fin m) ℂ) k j
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
      Matrix.add_apply, Finset.sum_add_distrib, mul_add, add_mul]
    ring
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_sub, RingHom.id_apply]
    ring_nf

private lemma blockMat_zero_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    blockMat a r B 0 0 = a := by simp [blockMat]

private lemma blockMat_zero_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin m) : blockMat a r B 0 j.succ = r j := by simp [blockMat]

private lemma blockMat_succ_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) : blockMat a r B i.succ 0 = 0 := by simp [blockMat]

private lemma blockMat_succ_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : blockMat a r B i.succ j.succ = B i j := by simp [blockMat]

private lemma blockMat_mul_zero_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ) :
    (blockMat a r B * blockMat α u Y) 0 0 = a * α := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma blockMat_mul_zero_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin m) :
    (blockMat a r B * blockMat α u Y) 0 j.succ = a * u j + ∑ k : Fin m, r k * Y k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma blockMat_mul_succ_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) :
    (blockMat a r B * blockMat α u Y) i.succ 0 = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma blockMat_mul_succ_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    (blockMat a r B * blockMat α u Y) i.succ j.succ = ∑ k : Fin m, B i k * Y k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma mul_blockMat_zero_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ) :
    (blockMat α u Y * blockMat a r B) 0 0 = α * a := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma mul_blockMat_zero_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin m) :
    (blockMat α u Y * blockMat a r B) 0 j.succ = α * r j + ∑ k : Fin m, u k * B k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma mul_blockMat_succ_zero {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) :
    (blockMat α u Y * blockMat a r B) i.succ 0 = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma mul_blockMat_succ_succ {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (α : ℂ) (u : Fin m → ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    (blockMat α u Y * blockMat a r B) i.succ j.succ = ∑ k : Fin m, Y i k * B k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockMat]

private lemma comm_iff_cond {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (x : ℂ × (Fin m → ℂ) × CA B) :
    blockLinMap B x ∈ CA (blockMat a r B) ↔ condMap a r B x = 0 := by
  obtain ⟨α, u, Y⟩ := x
  change blockMat a r B * blockMat α u (Y : Matrix (Fin m) (Fin m) ℂ) =
      blockMat α u (Y : Matrix (Fin m) (Fin m) ℂ) * blockMat a r B ↔
    condMap a r B (α, u, Y) = 0
  constructor
  · intro h
    funext j
    have h1 := congrFun (congrFun h 0) (Fin.succ j)
    rw [blockMat_mul_zero_succ, mul_blockMat_zero_succ] at h1
    change ∑ k : Fin m, u k * B k j - a * u j + α * r j
      - ∑ k : Fin m, r k * (Y : Matrix (Fin m) (Fin m) ℂ) k j = 0
    linear_combination -h1
  · intro hF
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [blockMat_mul_zero_zero, mul_blockMat_zero_zero]
        ring
      · rw [blockMat_mul_zero_succ, mul_blockMat_zero_succ]
        have hFj := congrFun hF j'
        change ∑ k : Fin m, u k * B k j' - a * u j' + α * r j'
          - ∑ k : Fin m, r k * (Y : Matrix (Fin m) (Fin m) ℂ) k j' = 0 at hFj
        linear_combination -hFj
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [blockMat_mul_succ_zero, mul_blockMat_succ_zero]
      · rw [blockMat_mul_succ_succ, mul_blockMat_succ_succ]
        have hY := Y.2
        change B * (Y : Matrix (Fin m) (Fin m) ℂ) = (Y : Matrix (Fin m) (Fin m) ℂ) * B at hY
        have hij := congrFun (congrFun hY i') j'
        simpa [Matrix.mul_apply] using hij

private lemma blockLinMap_injective {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    Function.Injective (blockLinMap B) := by
  intro x y hxy
  obtain ⟨α, u, Y⟩ := x
  obtain ⟨α', u', Y'⟩ := y
  simp only [blockLinMap] at hxy
  have hα : α = α' := by
    simpa [blockMat] using congrFun (congrFun hxy 0) 0
  have hu : u = u' := by
    funext j
    simpa [blockMat] using congrFun (congrFun hxy 0) (Fin.succ j)
  have hY : Y = Y' := by
    apply Subtype.ext
    funext i j
    simpa [blockMat] using congrFun (congrFun hxy (Fin.succ i)) (Fin.succ j)
  rw [hα, hu, hY]

private lemma finrank_CA_blockMat_ge {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    Module.finrank ℂ (CA (blockMat a r B)) ≥ Module.finrank ℂ (CA B) + 1 := by
  let D := ℂ × (Fin m → ℂ) × CA B
  let Φ := blockLinMap B
  let F := condMap a r B
  let Ψ : F.ker →ₗ[ℂ] CA (blockMat a r B) :=
    { toFun := fun x => ⟨Φ x.1, (comm_iff_cond a r B x.1).mpr x.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  have hΨinj : Function.Injective Ψ := by
    intro x y hxy
    apply Subtype.ext
    apply blockLinMap_injective B
    have := congrArg Subtype.val hxy
    simpa [Ψ, Φ] using this
  have h1 : Module.finrank ℂ F.ker ≤ Module.finrank ℂ (CA (blockMat a r B)) :=
    LinearMap.finrank_le_finrank_of_injective hΨinj
  have h2 : Module.finrank ℂ F.ker + Module.finrank ℂ F.range = Module.finrank ℂ D := by
    rw [add_comm]
    exact LinearMap.finrank_range_add_finrank_ker F
  have h3 : Module.finrank ℂ F.range ≤ m := by
    have hle : F.range ≤ (⊤ : Submodule ℂ (Fin m → ℂ)) := le_top
    have h := Submodule.finrank_mono hle
    rwa [finrank_top, Module.finrank_fin_fun] at h
  have hD : Module.finrank ℂ D = 1 + m + Module.finrank ℂ (CA B) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    ring
  have hbound : Module.finrank ℂ (CA B) + 1 ≤ Module.finrank ℂ F.ker := by
    omega
  exact le_trans hbound h1

/-- 矩阵版本的特征向量存在性（代数闭域上）。 -/
private lemma exists_eigenvector_matrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∃ (lam : ℂ) (v : Fin (m + 1) → ℂ), v ≠ 0 ∧ A *ᵥ v = lam • v := by
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff] at hv
  obtain ⟨hvmem, hvne⟩ := hv
  refine ⟨lam, v, hvne, ?_⟩
  have h := Module.End.mem_eigenspace_iff.mp hvmem
  simpa [Matrix.toLin'_apply] using h

/-- 由非零向量 `v` 与指标 `i0`（`v i0 ≠ 0`）构造的可逆矩阵：第 0 列为 `v`，
其余列取标准基向量，使得除 `i0` 外的坐标由 `e_0, e_k (k ≠ 0, i0)` 张成。 -/
private def eigenBasisMat {m : ℕ} (v : Fin (m + 1) → ℂ) (i0 : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun j k => if k = 0 then v j
    else if k = i0 then (if j = 0 then 1 else 0)
    else if j = k then 1 else 0

private lemma eigenBasisMat_apply_zero {m : ℕ} (v : Fin (m + 1) → ℂ) (i0 : Fin (m + 1))
    (j : Fin (m + 1)) : eigenBasisMat v i0 j 0 = v j := by
  simp [eigenBasisMat]

private lemma eigenBasisMat_apply_ne_zero {m : ℕ} (v : Fin (m + 1) → ℂ) (i0 : Fin (m + 1))
    (j k : Fin (m + 1)) (hk : k ≠ 0) :
    eigenBasisMat v i0 j k =
      if j = (if k = i0 then (0 : Fin (m + 1)) else k) then 1 else 0 := by
  unfold eigenBasisMat
  rw [ite_eq_right hk]
  by_cases hki : k = i0
  · simp [hki]
  · simp [hki]

private lemma eigenBasisMat_i0_apply_ne_zero {m : ℕ} (v : Fin (m + 1) → ℂ)
    (i0 : Fin (m + 1)) (k : Fin (m + 1)) (hk : k ≠ 0) :
    eigenBasisMat v i0 i0 k = 0 := by
  rw [eigenBasisMat_apply_ne_zero v i0 i0 k hk]
  have hne : i0 ≠ (if k = i0 then (0 : Fin (m + 1)) else k) := by
    by_cases hki : k = i0
    · subst hki
      simpa using hk
    · have hπ : (if k = i0 then (0 : Fin (m + 1)) else k) = k := by simp [hki]
      rw [hπ]
      exact fun h => hki h.symm
  simp [hne]

/-- 映射 `k ↦ (k = i0 ? 0 : k)` 在非零指标上是单射。 -/
private lemma pi_inj_on {m : ℕ} {i0 k0 k : Fin (m + 1)} (hk : k ≠ 0) (hk0 : k0 ≠ 0)
    (h : (if k = i0 then (0 : Fin (m + 1)) else k) =
      (if k0 = i0 then (0 : Fin (m + 1)) else k0)) : k = k0 := by
  by_cases hki : k = i0
  · rw [ite_eq_left hki] at h
    by_cases hk0i : k0 = i0
    · rw [ite_eq_left hk0i] at h
      exact hki.trans hk0i.symm
    · rw [ite_eq_right hk0i] at h
      exact absurd h.symm hk0
  · rw [ite_eq_right hki] at h
    by_cases hk0i : k0 = i0
    · rw [ite_eq_left hk0i] at h
      exact absurd h hk
    · rw [ite_eq_right hk0i] at h
      exact h

private lemma eigenBasisMat_linearIndependent_col {m : ℕ} (v : Fin (m + 1) → ℂ)
    (i0 : Fin (m + 1)) (hi0 : v i0 ≠ 0) :
    LinearIndependent ℂ (eigenBasisMat v i0).col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ j : Fin (m + 1),
      ∑ k : Fin (m + 1), c k * eigenBasisMat v i0 j k = 0 := by
    intro j
    have h := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.col_apply] at h
    exact h
  have h0 : c 0 = 0 := by
    have h := hsum i0
    rw [Finset.sum_eq_single 0] at h
    · rw [eigenBasisMat_apply_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hi0
    · intro k _ hk
      rw [eigenBasisMat_i0_apply_ne_zero v i0 k hk, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  intro k0
  by_cases hk0 : k0 = 0
  · subst hk0
    exact h0
  · let r : Fin (m + 1) := if k0 = i0 then 0 else k0
    have hr : r = if k0 = i0 then (0 : Fin (m + 1)) else k0 := rfl
    have h := hsum r
    rw [Finset.sum_eq_single k0] at h
    · have hPrk0 : eigenBasisMat v i0 r k0 = 1 := by
        rw [eigenBasisMat_apply_ne_zero v i0 r k0 hk0]
        have : r = (if k0 = i0 then (0 : Fin (m + 1)) else k0) := hr
        simp [this]
      rw [hPrk0, mul_one] at h
      exact h
    · intro k _ hk
      by_cases hk0' : k = 0
      · subst hk0'
        rw [h0, zero_mul]
      · have hP : eigenBasisMat v i0 r k = 0 := by
          rw [eigenBasisMat_apply_ne_zero v i0 r k hk0']
          have hne : r ≠ (if k = i0 then (0 : Fin (m + 1)) else k) := by
            intro heq
            have hπeq : (if k = i0 then (0 : Fin (m + 1)) else k) =
                (if k0 = i0 then (0 : Fin (m + 1)) else k0) := by
              rw [← heq, hr]
            exact hk (pi_inj_on hk0' hk0 hπeq)
          simp [hne]
        rw [hP, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

private lemma eigenBasisMat_det_isUnit {m : ℕ} (v : Fin (m + 1) → ℂ)
    (i0 : Fin (m + 1)) (hi0 : v i0 ≠ 0) : IsUnit (eigenBasisMat v i0).det := by
  have hli := eigenBasisMat_linearIndependent_col v i0 hi0
  have hns : (eigenBasisMat v i0).Nonsingular := Matrix.linearIndependent_col_iff.mp hli
  exact isUnit_iff_ne_zero.mpr ((Matrix.nonsingular_iff_det_ne_zero).mp hns)

private lemma eigenBasisMat_mulVec_e0 {m : ℕ} (v : Fin (m + 1) → ℂ) (i0 : Fin (m + 1)) :
    eigenBasisMat v i0 *ᵥ (fun k : Fin (m + 1) => if k = 0 then (1 : ℂ) else 0) = v := by
  funext j
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 0]
  · simp [eigenBasisMat]
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma mulVec_e0_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (j : Fin (m + 1)) :
    (M *ᵥ (fun k : Fin (m + 1) => if k = 0 then (1 : ℂ) else 0)) j = M j 0 := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- 第 8-5 题：一般矩阵的中心化子维数至少为 `n`。

对 `n` 归纳：取 `A` 的特征值 `λ` 与特征向量 `v ≠ 0`，构造可逆矩阵 `P`（第 0 列为 `v`），
令 `A' = P⁻¹ A P`，则 `A'` 的第 0 列为 `λ e_0`，故 `A' = blockMat λ r B` 为分块上三角。
由相似不变性 `finrank C_A = finrank C_{A'}`，再用分块引理
`finrank C_{A'} ≥ finrank C_B + 1` 与归纳假设 `finrank C_B ≥ n - 1` 即得。 -/
theorem p8_5 : p8_5_stmt := by
  intro n
  induction n with
  | zero =>
    intro A
    exact Nat.zero_le _
  | succ m ih =>
    intro A
    obtain ⟨lam, v, hvne, hAv⟩ := exists_eigenvector_matrix A
    have hex : ∃ i : Fin (m + 1), v i ≠ 0 := by
      by_contra h
      exact hvne (funext fun i => by
        by_contra hi
        exact h ⟨i, hi⟩)
    obtain ⟨i0, hi0⟩ := hex
    let P := eigenBasisMat v i0
    have hPunit : IsUnit P.det := eigenBasisMat_det_isUnit v i0 hi0
    let e0 : Fin (m + 1) → ℂ := fun k => if k = 0 then (1 : ℂ) else 0
    have hPv : P *ᵥ e0 = v := by
      simpa [P, e0] using eigenBasisMat_mulVec_e0 v i0
    let A' := P⁻¹ * A * P
    have hcol0 : A' *ᵥ e0 = lam • e0 := by
      calc A' *ᵥ e0
          = P⁻¹ *ᵥ (A *ᵥ (P *ᵥ e0)) := by
              simp only [A', e0, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = P⁻¹ *ᵥ (A *ᵥ v) := by rw [hPv]
          _ = P⁻¹ *ᵥ (lam • v) := by rw [hAv]
          _ = lam • (P⁻¹ *ᵥ v) := by rw [Matrix.mulVec_smul]
          _ = lam • (P⁻¹ *ᵥ (P *ᵥ e0)) := by rw [hPv]
          _ = lam • ((P⁻¹ * P) *ᵥ e0) := by rw [Matrix.mulVec_mulVec]
          _ = lam • e0 := by rw [Matrix.nonsing_inv_mul P hPunit, Matrix.one_mulVec]
    have hA'0 : ∀ i : Fin m, A' i.succ 0 = 0 := by
      intro i
      have h := congrFun hcol0 (Fin.succ i)
      rw [mulVec_e0_apply] at h
      simpa [e0] using h
    let B : Matrix (Fin m) (Fin m) ℂ := fun i j => A' i.succ j.succ
    have hA'eq : A' = blockMat (A' 0 0) (fun j : Fin m => A' 0 j.succ) B := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockMat]
      · simp [blockMat]
      · simp [blockMat, hA'0 i']
      · simp [blockMat, B]
    have hfin : Module.finrank ℂ (CA A) = Module.finrank ℂ (CA A') := by
      apply finrank_CA_eq_of_similar
      exact ⟨P, hPunit, rfl⟩
    rw [hfin, hA'eq]
    have hblock := finrank_CA_blockMat_ge (A' 0 0) (fun j : Fin m => A' 0 j.succ) B
    have hB := ih B
    omega

/-- 第 8 题整题：8-1 至 8-5 的合取。 -/
theorem p8 : p8_stmt :=
  ⟨p8_1, p8_2, p8_3, p8_4, p8_5⟩

end

end awesome_exams.ma111.midterm.y2020_spring.p8
