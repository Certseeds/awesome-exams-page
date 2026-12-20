module

public import awesome_exams.ma117.final.y2021_fall.p5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p5

public section

private lemma hasDerivAt_logb (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (curve5 a) (x⁻¹ / Real.log a) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  unfold curve5 Real.logb
  exact hlog.div_const (Real.log a)

theorem p5 : p5_stmt := by
  intro a ha ha1
  constructor
  · rintro ⟨x, hx, hval, hderiv⟩
    have hx0 : x ≠ 0 := hx.ne'
    have hlogane : Real.log a ≠ 0 := by
      intro h
      have : a = 1 := by
        rw [← Real.exp_log ha, h, Real.exp_zero]
      exact ha1 this
    have hd0 : x⁻¹ / Real.log a = 1 :=
      (hasDerivAt_logb a x hx).unique hderiv
    have hloga_eq : Real.log a = x⁻¹ := by
      have := hd0
      rw [div_eq_iff hlogane] at this
      simpa using this.symm
    have hlogx : Real.log x = 1 := by
      have hv := hval
      unfold curve5 Real.logb at hv
      field_simp [hlogane] at hv
      rw [hloga_eq] at hv
      field_simp [hx0] at hv
      exact hv
    have hx_eq : x = Real.exp 1 := by
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ = Real.exp 1 := by rw [hlogx]
    have hloga_final : Real.log a = 1 / Real.exp 1 := by
      rw [hloga_eq, hx_eq]
      rw [inv_eq_one_div]
    calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ = Real.exp (1 / Real.exp 1) := by rw [hloga_final]
  · intro haeq
    subst a
    refine ⟨Real.exp 1, Real.exp_pos 1, ?_, ?_⟩
    · unfold curve5 Real.logb
      rw [Real.log_exp, Real.log_exp]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he]
    · have hd := hasDerivAt_logb (Real.exp (1 / Real.exp 1)) (Real.exp 1) (Real.exp_pos 1)
      convert hd using 1
      rw [Real.log_exp]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he]

end

end awesome_exams.ma117.final.y2021_fall.p5
