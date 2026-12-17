module

public import awesome_exams.ma111.final.y2024_spring.p8_123.statement


import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open scoped Matrix

namespace awesome_exams.ma111.final.y2024_spring.p8_123

open awesome_exams.ma111.final.y2024_spring.p8

public section

/-!
# 2024 春 高等代数 II 期末 第 8 题（8-1、8-2、8-3）：解答

本文件依次证明：
- `p8_1`：`d = 2` 时友矩阵 `comp 2 ![c0, c1]` 到其 Jordan 标准形的显式相似变换
  （重根、两个互异根两种情形）；
- `p8_2`：递推数列 `fibRec a b` 的显式公式（`s ≠ 0` 与 `s = 0` 两个分支）；
- `p8_3`：友矩阵 `comp d c` 的次数 `≤ d - 1` 的零化多项式只有零多项式。

最后 `p8_123` 为三者的合取。证明中所有记号（`comp`、`polyP`、`J2`、`Pdouble`、
`Jdistinct`、`Pdistinct`、`fibRec`）均来自 `p8.defs`。
-/

theorem p8_1 : awesome_exams.ma111.final.y2024_spring.p8.p8_1_stmt := by
  constructor
  · intro c0 c1 lam h
    have h0 : c0 = lam ^ 2 := by
      have hh := congrArg (fun p : Polynomial ℂ => p.eval 0) h
      simp [polyP, Fin.sum_univ_two] at hh
      ring_nf at hh
      exact hh
    have h1eq : c1 = -2 * lam := by
      have hh := congrArg (fun p : Polynomial ℂ => p.eval 1) h
      simp [polyP, Fin.sum_univ_two] at hh
      ring_nf at hh
      linear_combination hh - h0
    rw [h0, h1eq]
    have hCJ : comp 2 ![lam ^ 2, -2 * lam] * Pdouble lam = Pdouble lam * J2 lam := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [comp, Pdouble, J2, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    have hdet : (Pdouble lam).det = -1 := by
      rw [Matrix.det_fin_two]; simp [Pdouble]
    have hPunit : IsUnit (Pdouble lam).det := by
      rw [hdet]; exact isUnit_neg_one
    have hPP : Pdouble lam * (Pdouble lam)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPunit
    calc comp 2 ![lam ^ 2, -2 * lam]
        = comp 2 ![lam ^ 2, -2 * lam] * 1 := by rw [mul_one]
      _ = comp 2 ![lam ^ 2, -2 * lam] * (Pdouble lam * (Pdouble lam)⁻¹) := by rw [hPP]
      _ = (comp 2 ![lam ^ 2, -2 * lam] * Pdouble lam) * (Pdouble lam)⁻¹ := by rw [mul_assoc]
      _ = (Pdouble lam * J2 lam) * (Pdouble lam)⁻¹ := by rw [hCJ]
      _ = Pdouble lam * J2 lam * (Pdouble lam)⁻¹ := rfl
  · intro c0 c1 lam mu hne h
    have h0 : c0 = lam * mu := by
      have hh := congrArg (fun p : Polynomial ℂ => p.eval 0) h
      simp [polyP, Fin.sum_univ_two] at hh
      ring_nf at hh
      exact hh
    have h1eq : c1 = -(lam + mu) := by
      have hh := congrArg (fun p : Polynomial ℂ => p.eval 1) h
      simp [polyP, Fin.sum_univ_two] at hh
      ring_nf at hh
      linear_combination hh - h0
    rw [h0, h1eq]
    have hCJ : comp 2 ![lam * mu, -(lam + mu)] * Pdistinct (-(lam + mu)) lam mu =
        Pdistinct (-(lam + mu)) lam mu * Jdistinct lam mu := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [comp, Pdistinct, Jdistinct, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hdet : (Pdistinct (-(lam + mu)) lam mu).det = lam - mu := by
      rw [Matrix.det_fin_two]; simp [Pdistinct]; ring
    have hPunit : IsUnit (Pdistinct (-(lam + mu)) lam mu).det := by
      rw [hdet]
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hPP : Pdistinct (-(lam + mu)) lam mu * (Pdistinct (-(lam + mu)) lam mu)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hPunit
    calc comp 2 ![lam * mu, -(lam + mu)]
        = comp 2 ![lam * mu, -(lam + mu)] * 1 := by rw [mul_one]
      _ = comp 2 ![lam * mu, -(lam + mu)] *
            (Pdistinct (-(lam + mu)) lam mu * (Pdistinct (-(lam + mu)) lam mu)⁻¹) := by rw [hPP]
      _ = (comp 2 ![lam * mu, -(lam + mu)] * Pdistinct (-(lam + mu)) lam mu) *
            (Pdistinct (-(lam + mu)) lam mu)⁻¹ := by rw [mul_assoc]
      _ = (Pdistinct (-(lam + mu)) lam mu * Jdistinct lam mu) *
            (Pdistinct (-(lam + mu)) lam mu)⁻¹ := by rw [hCJ]
      _ = Pdistinct (-(lam + mu)) lam mu * Jdistinct lam mu *
            (Pdistinct (-(lam + mu)) lam mu)⁻¹ := rfl

theorem p8_2 : awesome_exams.ma111.final.y2024_spring.p8.p8_2_stmt := by
  intro a b s hs
  constructor
  · intro hs0
    set r1 : ℂ := (a + s) / 2 with hr1def
    set r2 : ℂ := (a - s) / 2 with hr2def
    have hsum : r1 + r2 = a := by rw [hr1def, hr2def]; ring
    have hdiff : r1 - r2 = s := by rw [hr1def, hr2def]; ring
    have h4 : (a + s) * (a - s) = -4 * b := by
      have : (a + s) * (a - s) = a ^ 2 - s ^ 2 := by ring
      rw [this, hs]; ring
    have hprod : r1 * r2 = -b := by
      rw [hr1def, hr2def]
      calc ((a + s) / 2) * ((a - s) / 2) = ((a + s) * (a - s)) / 4 := by ring
        _ = (-4 * b) / 4 := by rw [h4]
        _ = -b := by ring
    have hr1 : r1 ^ 2 = a * r1 + b := by
      calc r1 ^ 2 = r1 * (r1 + r2) - r1 * r2 := by ring
        _ = r1 * a - (-b) := by rw [hsum, hprod]
        _ = a * r1 + b := by ring
    have hr2 : r2 ^ 2 = a * r2 + b := by
      calc r2 ^ 2 = r2 * (r1 + r2) - r1 * r2 := by ring
        _ = r2 * a - (-b) := by rw [hsum, hprod]
        _ = a * r2 + b := by ring
    have hstep : ∀ n : ℕ, ((r1 ^ (n + 2) - r2 ^ (n + 2)) / s) =
        a * ((r1 ^ (n + 1) - r2 ^ (n + 1)) / s) + b * ((r1 ^ n - r2 ^ n) / s) := by
      intro n
      rw [pow_add r1 n 2, pow_add r2 n 2, hr1, hr2, pow_succ r1 n, pow_succ r2 n]
      field_simp [hs0]
      ring
    apply Nat.twoStepInduction
    · simp [fibRec]
    · change (1 : ℂ) = (r1 ^ 1 - r2 ^ 1) / s
      rw [pow_one, pow_one, hdiff]
      exact (div_self hs0).symm
    · intro n ih1 ih2
      rw [show fibRec a b (n + 2) = a * fibRec a b (n + 1) + b * fibRec a b n from rfl, ih2, ih1]
      exact (hstep n).symm
  · intro hs0
    have h4 : a ^ 2 + 4 * b = 0 := by simpa [hs0] using hs.symm
    have hb : b = -(a / 2) ^ 2 := by
      have h4' : 4 * b = -(a ^ 2) := by
        calc 4 * b = (a ^ 2 + 4 * b) - a ^ 2 := by ring
          _ = 0 - a ^ 2 := by rw [h4]
          _ = -(a ^ 2) := by ring
      calc b = (4 * b) / 4 := by ring
        _ = (-(a ^ 2)) / 4 := by rw [h4']
        _ = -(a / 2) ^ 2 := by ring
    set r : ℂ := a / 2 with hrdef
    have ha : a = 2 * r := by rw [hrdef]; ring
    have hbr : b = -r ^ 2 := hb
    apply Nat.twoStepInduction
    · simp [fibRec]
    · simp [fibRec]
    · intro n ih1 ih2
      rw [show fibRec a b (n + 2) = a * fibRec a b (n + 1) + b * fibRec a b n from rfl, ih2, ih1]
      rcases n with _ | k
      · -- n = 0
        rw [ha, hbr]
        norm_num
      · -- n = k + 1
        rw [ha, hbr]
        have e1 : k + 1 + 1 - 1 = k + 1 := by omega
        have e2 : k + 1 - 1 = k := by omega
        have e3 : k + 1 + 2 - 1 = k + 2 := by omega
        rw [e1, e2, e3, pow_add r k 2, pow_add r k 1]
        push_cast
        ring

/-- 标准基向量：第 `k` 个坐标为 `1`，其余为 `0`（`k` 越界时为零向量）。 -/
private def stdBasis (d : ℕ) (k : ℕ) : Fin d → ℂ :=
  fun i => if i.val = k then 1 else 0

/-- 友矩阵 `comp d c` 把标准基向量 `stdBasis d k` 送到 `stdBasis d (k+1)`
（当 `k+1 < d`）。 -/
private lemma comp_mulVec_stdBasis {d : ℕ} (c : Fin d → ℂ) {k : ℕ} (hk : k + 1 < d) :
    comp d c *ᵥ stdBasis d k = stdBasis d (k + 1) := by
  funext i
  rw [Matrix.mulVec_apply, Matrix.row, dotProduct]
  simp only [stdBasis]
  have hk' : k < d := by omega
  have hsum : ∑ j : Fin d, comp d c i j * (if j.val = k then (1 : ℂ) else 0)
      = comp d c i ⟨k, hk'⟩ := by
    rw [Finset.sum_eq_single (⟨k, hk'⟩ : Fin d)]
    · simp
    · intro b _ hne
      have hbv : b.val ≠ k := by
        intro h
        exact hne (Fin.ext h)
      simp [hbv]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  have hkne : k ≠ d - 1 := by omega
  simp only [comp]
  rw [ite_eq_right hkne]

/-- `(comp d c)^k` 作用在 `stdBasis d 0` 上得到 `stdBasis d k`（当 `k < d`）。 -/
private lemma pow_mulVec_stdBasis {d : ℕ} (c : Fin d → ℂ) :
    ∀ k : ℕ, k < d → (comp d c) ^ k *ᵥ stdBasis d 0 = stdBasis d k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k < d := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk']
    exact comp_mulVec_stdBasis c hk

/-- 8-3 的核心：次数 `≤ d-1` 的零化多项式必为零多项式。 -/
private lemma coeff_eq_zero_of_aeval_zero {d : ℕ} (hd : 0 < d) (c : Fin d → ℂ)
    (q : Polynomial ℂ) (hdeg : q.natDegree ≤ d - 1)
    (hq : Polynomial.aeval (comp d c) q = 0) : q = 0 := by
  have hpow : ∀ k < q.natDegree + 1, q.coeff k = 0 := by
    intro k hk
    have hkd : k < d := by omega
    have hsum : ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • stdBasis d i = 0 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M *ᵥ stdBasis d 0) hq
      rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Matrix.zero_mulVec] at h
      simp only [Matrix.smul_mulVec] at h
      have hterm : ∀ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i • ((comp d c) ^ i *ᵥ stdBasis d 0) = q.coeff i • stdBasis d i := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [pow_mulVec_stdBasis c i (by omega)]
      rwa [Finset.sum_congr rfl hterm] at h
    have hk0 := congrArg (fun v : Fin d → ℂ => v ⟨k, hkd⟩) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      stdBasis] at hk0
    have hsumk : ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i * (if k = i then (1 : ℂ) else 0) = q.coeff k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne
        simp [Ne.symm hne]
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

theorem p8_3 : awesome_exams.ma111.final.y2024_spring.p8.p8_3_stmt := by
  intro d hd c q hdeg hq
  exact coeff_eq_zero_of_aeval_zero hd c q hdeg hq

/-- 第 8 题（8-1、8-2、8-3）合取：由前三个定理直接得到。 -/
theorem p8_123 : p8_123_stmt := ⟨p8_1, p8_2, p8_3⟩

end

end awesome_exams.ma111.final.y2024_spring.p8_123
