module

public import awesome_exams.ma127.midterm.y2021_spring.p2_5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_5

@[expose] public section

open Filter
open scoped Topology

private lemma gamma_eq_exp {γ : ℝ → ℝ}
    (hrel : ∀ x : ℝ, 0 < x → 0 < γ x + 2 ∧ (γ x + 2) ^ x = 2 * x)
    {x : ℝ} (hx : 0 < x) :
    γ x = Real.exp (Real.log (2 * x) / x) - 2 := by
  have hux_pos : 0 < γ x + 2 := (hrel x hx).1
  have hpow : (γ x + 2) ^ x = 2 * x := (hrel x hx).2
  have hlogeq : Real.log ((γ x + 2) ^ x) = Real.log (2 * x) := by rw [hpow]
  rw [Real.log_rpow hux_pos] at hlogeq
  have hlx : Real.log (γ x + 2) = Real.log (2 * x) / x := by
    rw [eq_div_iff hx.ne']
    simpa [mul_comm] using hlogeq
  have hux : γ x + 2 = Real.exp (Real.log (2 * x) / x) := by
    rw [← hlx]
    exact (Real.exp_log hux_pos).symm
  linarith

private lemma hasDerivAt_H :
    HasDerivAt (fun x : ℝ => Real.exp (Real.log (2 * x) / x) - 2)
      (2 - 2 * Real.log 2) 1 := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (2 * x)) 1 1 := by
    have h := hlin.log (show (2 * 1 : ℝ) ≠ 0 by norm_num)
    convert h using 1
    norm_num
  have hid : HasDerivAt (fun x : ℝ => x) 1 1 := hasDerivAt_id 1
  have hquot : HasDerivAt (fun x : ℝ => Real.log (2 * x) / x) (1 - Real.log 2) 1 := by
    have h := hlog.div hid (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    simp
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (Real.log (2 * x) / x))
      (2 - 2 * Real.log 2) 1 := by
    have h := hquot.exp
    convert h using 1
    have h2 : Real.log (2 * 1) / 1 = Real.log 2 := by norm_num
    rw [h2, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hH : HasDerivAt (fun x : ℝ => Real.exp (Real.log (2 * x) / x) - 2)
      (2 - 2 * Real.log 2) 1 := by
    simpa using hexp.sub_const 2
  exact hH

theorem p2_5 : p2_5_stmt := by
  intro γ hγ0 hrel
  have heq : γ =ᶠ[𝓝 (1 : ℝ)] fun x : ℝ => Real.exp (Real.log (2 * x) / x) - 2 := by
    have hIoi : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < x :=
      Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hIoi] with x hx
    exact gamma_eq_exp hrel hx
  convert (hasDerivAt_H.congr_of_eventuallyEq heq) using 1

end

end awesome_exams.ma127.midterm.y2021_spring.p2_5
