module

public import awesome_exams.ma117.midterm.y2019_fall.p7.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p7

@[expose] public section

private lemma tanLinearization_value :
    tanLinearization (11 * Real.pi / 60) = Real.sqrt 3 / 3 + Real.pi / 45 := by
  unfold tanLinearization
  have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by
    intro h
    rw [h] at hsqrt_sq
    norm_num at hsqrt_sq
  have htan : Real.tan (Real.pi / 6) = Real.sqrt 3 / 3 := by
    rw [Real.tan_pi_div_six, div_eq_div_iff hsqrt_ne (by norm_num)]
    nlinarith [hsqrt_sq]
  have hderiv : deriv Real.tan (Real.pi / 6) = 4 / 3 := by
    rw [Real.deriv_tan, Real.cos_pi_div_six]
    field_simp
    nlinarith [hsqrt_sq]
  rw [htan, hderiv]
  ring

private lemma tanLinearization_lt :
    Real.sqrt 3 / 3 + Real.pi / 45 < Real.tan (11 * Real.pi / 60) := by
  set A : ℝ := Real.sqrt 3 / 3 with hAdef
  set H : ℝ := Real.pi / 60 with hHdef
  set T : ℝ := Real.tan H with hTdef
  have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by
    intro h
    rw [h] at hsqrt_sq
    norm_num at hsqrt_sq
  have htan6 : Real.tan (Real.pi / 6) = A := by
    rw [hAdef, Real.tan_pi_div_six, div_eq_div_iff hsqrt_ne (by norm_num)]
    nlinarith [hsqrt_sq]
  have hHpos : 0 < H := by rw [hHdef]; positivity
  have hHlt : H < Real.pi / 6 := by rw [hHdef]; linarith [Real.pi_pos]
  have hHlt2 : H < Real.pi / 2 := by linarith [Real.pi_pos]
  have hTpos : 0 < T := Real.tan_pos_of_pos_of_lt_pi_div_two hHpos hHlt2
  have hTH : H < T := Real.lt_tan hHpos hHlt2
  have hTA : T < A := by
    rw [hTdef, ← htan6]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hHpos.le
      (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 2) hHlt
  have hApos : 0 < A := by rw [hAdef]; positivity
  have hA_sq : A ^ 2 = 1 / 3 := by
    rw [hAdef]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    nlinarith [hsqrt_sq]
  have hATlt : A * T < 1 := by
    have hT2 : T ^ 2 < A ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hTA hApos
      have h2 := mul_lt_mul_of_pos_left hTA hTpos
      nlinarith
    nlinarith [hA_sq]
  have hdenpos : 0 < 1 - A * T := by linarith
  have htan_add : Real.tan (Real.pi / 6 + H) = (A + T) / (1 - A * T) := by
    have hxne_cos : Real.cos (Real.pi / 6) ≠ 0 := by
      rw [Real.cos_pi_div_six]; positivity
    have hyne_cos : Real.cos H ≠ 0 := by
      apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [Real.pi_pos]
    have hxne : ∀ k : ℤ, Real.pi / 6 ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 :=
      Real.cos_ne_zero_iff.mp hxne_cos
    have hyne : ∀ k : ℤ, H ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 :=
      Real.cos_ne_zero_iff.mp hyne_cos
    have h := Real.tan_add' (x := Real.pi / 6) (y := H) ⟨hxne, hyne⟩
    rw [htan6] at h
    simpa only [← hTdef, ← hAdef] using h
  have harg : (11 * Real.pi / 60 : ℝ) = Real.pi / 6 + H := by rw [hHdef]; ring
  rw [harg, htan_add]
  have htarget : A + Real.pi / 45 = A + (4 / 3) * H := by rw [hHdef]; ring
  rw [htarget]
  rw [lt_div_iff₀ hdenpos]
  have h1 : (A + (4 / 3) * H) * (1 - A * T) =
      A + (4 / 3) * H - A ^ 2 * T - (4 / 3) * A * H * T := by ring
  rw [h1, hA_sq]
  nlinarith [hTH, hApos, hTpos, hHpos, mul_pos hApos hTpos,
    mul_pos (mul_pos hApos hHpos) hTpos]

theorem p7 : p7_stmt := ⟨tanLinearization_value, tanLinearization_lt⟩

end

end awesome_exams.ma117.midterm.y2019_fall.p7
