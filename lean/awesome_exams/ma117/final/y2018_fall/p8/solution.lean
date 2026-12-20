module

public import awesome_exams.ma117.final.y2018_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p8

public section

theorem p8_1 : p8_1_stmt := by
  intro x hx0 hxpi
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hxltpi : x < Real.pi := by linarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxltpi
  have hsinne : Real.sin x ≠ 0 := hsinpos.ne'
  have hbasepos : 0 < Real.sin x / x := div_pos hsinpos hx0
  have hbase : HasDerivAt (fun y : ℝ => Real.sin y / y)
      ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
    have h := (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hxne
    have hfun : Real.sin / id = fun y : ℝ => Real.sin y / y := by
      ext y
      simp [Pi.div_apply]
    have hval : (Real.cos x * id x - Real.sin x * 1) / (id x) ^ 2 =
        (Real.cos x * x - Real.sin x) / x ^ 2 := by
      simp
    rw [hfun, hval] at h
    exact h
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hpow := hbase.rpow hx2 hbasepos
  have hfun : (fun y : ℝ => (Real.sin y / y) ^ (y ^ 2)) = f1 := by
    funext y
    rfl
  rw [hfun] at hpow
  have hD : ((Real.cos x * x - Real.sin x) / x ^ 2) * x ^ 2 *
        (Real.sin x / x) ^ (x ^ 2 - 1) +
        (2 * x) * (Real.sin x / x) ^ (x ^ 2) * Real.log (Real.sin x / x) =
      f1 x * (2 * x * Real.log (Real.sin x / x) +
        x ^ 2 * (Real.cos x / Real.sin x) - x) := by
    rw [show f1 x = (Real.sin x / x) ^ (x ^ 2) from rfl]
    rw [Real.rpow_sub hbasepos (x ^ 2) 1, Real.rpow_one]
    field_simp [hxne, hsinne]
    ring
  rw [hD] at hpow
  exact hpow

theorem p8_2 : p8_2_stmt := by
  intro x hx
  have hx2ne : x - 2 ≠ 0 := by linarith
  have hx3ne : x + 3 ≠ 0 := by linarith
  have hdenne : (x - 2) * (x + 3) ≠ 0 := mul_ne_zero hx2ne hx3ne
  have hnum : HasDerivAt (fun y : ℝ => (y + 2) * (y - 1)) (2 * x + 1) x := by
    have h1 : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id x).add_const 2
    have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h := h1.mul h2
    convert h using 1
    ring
  have hden : HasDerivAt (fun y : ℝ => (y - 2) * (y + 3)) (2 * x + 1) x := by
    have h1 : HasDerivAt (fun y : ℝ => y - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h2 : HasDerivAt (fun y : ℝ => y + 3) 1 x := (hasDerivAt_id x).add_const 3
    have h := h1.mul h2
    convert h using 1
    ring
  have hg2_eq : HasDerivAt g2 (-(4 : ℝ) * (2 * x + 1) / (x ^ 2 + x - 6) ^ 2) x := by
    have hdiv := hnum.div hden hdenne
    have hg2_fun : ((fun y : ℝ => (y + 2) * (y - 1)) /
        (fun y : ℝ => (y - 2) * (y + 3))) = g2 := by
      funext y
      unfold g2
      simp [Pi.div_apply]
    rw [hg2_fun] at hdiv
    have hd : (x - 2) * (x + 3) = x ^ 2 + x - 6 := by ring
    have hdenne2 : x ^ 2 + x - 6 ≠ 0 := by
      rw [← hd]
      exact mul_ne_zero hx2ne hx3ne
    have hval : (((2 * x + 1) * ((x - 2) * (x + 3)) -
        (x + 2) * (x - 1) * (2 * x + 1)) / ((x - 2) * (x + 3)) ^ 2) =
        (-(4 : ℝ) * (2 * x + 1) / (x ^ 2 + x - 6) ^ 2) := by
      rw [hd]
      field_simp [hdenne2]
      ring
    rw [hval] at hdiv
    exact hdiv
  have hf2 := hg2_eq.pow 5
  have hfun2 : g2 ^ 5 = f2 := by
    funext y
    simp [Pi.pow_apply, f2]
  rw [hfun2] at hf2
  have htarget : HasDerivAt f2
      (-(20 : ℝ) * (2 * x + 1) * g2 x ^ 4 / (x ^ 2 + x - 6) ^ 2) x := by
    have hd : (x - 2) * (x + 3) = x ^ 2 + x - 6 := by ring
    have hdenne2 : x ^ 2 + x - 6 ≠ 0 := by
      rw [← hd]
      exact mul_ne_zero hx2ne hx3ne
    convert hf2 using 1
    field_simp [hdenne2]
    ring
  exact htarget

theorem p8 : p8_stmt := ⟨p8_1, p8_2⟩

end

end awesome_exams.ma117.final.y2018_fall.p8
