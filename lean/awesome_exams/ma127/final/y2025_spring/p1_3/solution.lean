module

public import awesome_exams.ma127.final.y2025_spring.p1_3.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p1_3

open MeasureTheory

public section

private lemma inner_eq (x L U : ℝ) :
    ∫ y in L..U, (1 - x * y) = (U - L) - x / 2 * (U ^ 2 - L ^ 2) := by
  have hderiv : ∀ y ∈ Set.uIcc L U,
      HasDerivAt (fun y : ℝ => y - x * y ^ 2 / 2) (1 - x * y) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h3 : HasDerivAt (fun y : ℝ => x * y ^ 2 / 2) (x * (2 * y) / 2) y :=
      (h2.const_mul x).div_const 2
    have h := h1.sub h3
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => 1 - x * y) volume L U := by
    have hc : Continuous fun y : ℝ => 1 - x * y := by fun_prop
    exact hc.intervalIntegrable L U
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_left_eq : integral13Left = 13 / 8 := by
  unfold integral13Left
  have hcongr : (fun x : ℝ => ∫ y in -x..(2 - x ^ 2), (1 - x * y)) =
      fun x : ℝ => 2 - x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5 := by
    funext x
    rw [inner_eq]
    ring
  rw [hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
      HasDerivAt (fun x : ℝ => 2 * x - x ^ 2 / 2 - x ^ 3 / 3 + 5 * x ^ 4 / 8 - x ^ 6 / 12)
        (2 - x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5) x := by
    intro x _
    have hx : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h6 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * x ^ 5) x := by
      simpa using hasDerivAt_pow 6 x
    have hA : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) x := hx.const_mul 2
    have hB : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * x) / 2) x := h2.div_const 2
    have hC : HasDerivAt (fun x : ℝ => x ^ 3 / 3) ((3 * x ^ 2) / 3) x := h3.div_const 3
    have hD : HasDerivAt (fun x : ℝ => 5 * x ^ 4 / 8) ((5 * (4 * x ^ 3)) / 8) x :=
      (h4.const_mul 5).div_const 8
    have hE : HasDerivAt (fun x : ℝ => x ^ 6 / 12) ((6 * x ^ 5) / 12) x := h6.div_const 12
    have h := ((hA.sub hB).sub hC).add hD |>.sub hE
    convert h using 1
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => 2 - x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5) volume (-1) 0 := by
    have hc : Continuous
        fun x : ℝ => 2 - x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5 := by
      fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_right_eq : integral13Right = 17 / 24 := by
  unfold integral13Right
  have hcongr : (fun x : ℝ => ∫ y in x..(2 - x ^ 2), (1 - x * y)) =
      fun x : ℝ => 2 - 3 * x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5 := by
    funext x
    rw [inner_eq]
    ring
  rw [hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 2 * x - 3 * x ^ 2 / 2 - x ^ 3 / 3 + 5 * x ^ 4 / 8 - x ^ 6 / 12)
        (2 - 3 * x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5) x := by
    intro x _
    have hx : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h6 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * x ^ 5) x := by
      simpa using hasDerivAt_pow 6 x
    have hA : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) x := hx.const_mul 2
    have hB : HasDerivAt (fun x : ℝ => 3 * x ^ 2 / 2) ((3 * (2 * x)) / 2) x :=
      (h2.const_mul 3).div_const 2
    have hC : HasDerivAt (fun x : ℝ => x ^ 3 / 3) ((3 * x ^ 2) / 3) x := h3.div_const 3
    have hD : HasDerivAt (fun x : ℝ => 5 * x ^ 4 / 8) ((5 * (4 * x ^ 3)) / 8) x :=
      (h4.const_mul 5).div_const 8
    have hE : HasDerivAt (fun x : ℝ => x ^ 6 / 12) ((6 * x ^ 5) / 12) x := h6.div_const 12
    have h := ((hA.sub hB).sub hC).add hD |>.sub hE
    convert h using 1
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => 2 - 3 * x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5) volume 0 1 := by
    have hc : Continuous
        fun x : ℝ => 2 - 3 * x - x ^ 2 + (5 / 2) * x ^ 3 - (1 / 2) * x ^ 5 := by
      fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt integral13
  rw [integral_left_eq, integral_right_eq]
  norm_num

end

end awesome_exams.ma127.final.y2025_spring.p1_3
