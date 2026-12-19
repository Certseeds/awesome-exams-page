module

public import awesome_exams.ma102a.final.y2023_spring.p4.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p4

open MeasureTheory Set
open scoped Interval

public section

/-! # 第 4 题解答 -/

private lemma one_sub_cube_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < 1 - y ^ 3 := by
  have hlt : y ^ 3 < 1 := pow_lt_one₀ hy0.le hy1 (by norm_num)
  linarith

private lemma x4_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < x4 y := by
  unfold x4
  exact Real.rpow_pos_of_pos (one_sub_cube_pos hy0 hy1) _

private lemma x4_sq_eq_two_thirds {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (x4 y) ^ 2 = (1 - y ^ 3) ^ (2 / 3 : ℝ) := by
  have hbase := one_sub_cube_pos hy0 hy1
  have h2 : (x4 y) ^ 2 = (x4 y) ^ ((2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  rw [h2]
  unfold x4
  rw [← Real.rpow_mul hbase.le]
  norm_num

private lemma x4_sq_mul_inv_rpow {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (x4 y) ^ 2 * (1 - y ^ 3) ^ ((-2 : ℝ) / 3) = 1 := by
  have hbase := one_sub_cube_pos hy0 hy1
  rw [x4_sq_eq_two_thirds hy0 hy1, ← Real.rpow_add hbase]
  norm_num

private lemma x4_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt x4 (-(y ^ 2) / (x4 y) ^ 2) y := by
  have hbase := one_sub_cube_pos hy0 hy1
  have hx4ne : x4 y ≠ 0 := ne_of_gt (x4_pos hy0 hy1)
  have hbasefun : HasDerivAt (fun t : ℝ => 1 - t ^ 3) (-3 * y ^ 2) y := by
    have h := (hasDerivAt_pow 3 y).const_sub 1
    convert h using 1
    ring
  have hrpow : HasDerivAt (fun t : ℝ => (1 - t ^ 3) ^ ((1 : ℝ) / 3))
      ((-3 * y ^ 2) * ((1 : ℝ) / 3) * (1 - y ^ 3) ^ ((1 : ℝ) / 3 - 1)) y :=
    hbasefun.rpow_const (Or.inl (ne_of_gt hbase))
  change HasDerivAt (fun t : ℝ => (1 - t ^ 3) ^ ((1 : ℝ) / 3))
    (-(y ^ 2) / (x4 y) ^ 2) y
  have hexp : ((1 : ℝ) / 3 - 1) = (-2 : ℝ) / 3 := by norm_num
  rw [hexp] at hrpow
  have hprod := x4_sq_mul_inv_rpow hy0 hy1
  have hx4sqne : (x4 y) ^ 2 ≠ 0 := pow_ne_zero 2 hx4ne
  have hrpow_eq : (1 - y ^ 3) ^ ((-2 : ℝ) / 3) = 1 / (x4 y) ^ 2 := by
    have h1 := hprod
    field_simp at h1 ⊢
    linarith
  rw [hrpow_eq] at hrpow
  convert hrpow using 1
  field_simp

private lemma x4_cube_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (x4 y) ^ 3 = 1 - y ^ 3 := by
  have hbase := one_sub_cube_pos hy0 hy1
  have h3 : (x4 y) ^ 3 = (x4 y) ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  rw [h3]
  unfold x4
  rw [← Real.rpow_mul hbase.le]
  norm_num

private lemma lineIntegrand4_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    lineIntegrand4 y = 1 - 2 * y ^ 3 := by
  have hx4ne : x4 y ≠ 0 := ne_of_gt (x4_pos hy0 hy1)
  unfold lineIntegrand4
  have hderiv : deriv x4 y = -(y ^ 2) / (x4 y) ^ 2 := (x4_hasDerivAt hy0 hy1).deriv
  rw [hderiv, x4_cube_eq hy0 hy1]
  have hx4sqne : (x4 y) ^ 2 ≠ 0 := pow_ne_zero 2 hx4ne
  field_simp
  ring

theorem p4 : p4_stmt := by
  unfold p4_stmt lineIntegral4
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num)]
  · have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - (1 / 2) * x ^ 4) (1 - 2 * u ^ 3) u := by
      intro u _
      have hp : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by
        simpa using hasDerivAt_pow 4 u
      have h0 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
      have hcomp : HasDerivAt (fun x : ℝ => (1 / 2) * x ^ 4) (4 * u ^ 3 * (1 / 2)) u := by
        have h := hp.const_mul (1 / 2)
        convert h using 1
        ring
      have h := h0.sub hcomp
      have hfun : ((fun x : ℝ => x) - fun x : ℝ => (1 / 2) * x ^ 4) =
          (fun x : ℝ => x - (1 / 2) * x ^ 4) := by
        ext x
        simp [Pi.sub_apply]
      have h1 : HasDerivAt (fun x : ℝ => x - (1 / 2) * x ^ 4)
          (1 - 4 * u ^ 3 * (1 / 2)) u := by
        rw [hfun] at h
        exact h
      have hder : 1 - 4 * u ^ 3 * (1 / 2) = 1 - 2 * u ^ 3 := by ring
      exact h1.congr_deriv hder
    have hint : IntervalIntegrable (fun u : ℝ => 1 - 2 * u ^ 3) volume 0 1 := by
      have hcont : Continuous fun u : ℝ => 1 - 2 * u ^ 3 := by fun_prop
      exact hcont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · intro y hy
    exact lineIntegrand4_eq hy.1 hy.2

end

end awesome_exams.ma102a.final.y2023_spring.p4
