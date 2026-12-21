module

public import awesome_exams.ma127.final.y2019_spring.p3_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p3_2

public section

private lemma hasFDerivAt_f3_2 (p : ℝ × ℝ) :
    HasFDerivAt f3_2
      ((2 * p.1 + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 + 2 * p.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := h1.pow 2
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hprod : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := h1.mul h2
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring_nf
  have hsq2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := h2.pow 2
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have h := ((hsq1.add hprod).add hsq2).sub h2
  have hfun : f3_2 = fun q : ℝ × ℝ => q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 - q.2 := by
    ext q
    rfl
  rw [hfun]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring_nf

private lemma fderiv_f3_2_apply (p v : ℝ × ℝ) :
    fderiv ℝ f3_2 p v = (2 * p.1 + p.2) * v.1 + (p.1 + 2 * p.2 - 1) * v.2 := by
  rw [(hasFDerivAt_f3_2 p).fderiv]
  simp

theorem p3_2 : p3_2_stmt := by
  unfold p3_2_stmt MaxIncreaseDirection
  refine ⟨?_, ?_, ?_⟩
  · exact (hasFDerivAt_f3_2 ((-1 : ℝ), (2 : ℝ))).differentiableAt
  · norm_num
  · intro v hv
    rw [fderiv_f3_2_apply, fderiv_f3_2_apply]
    norm_num
    have hv2 : v.2 ≤ 1 := by
      have h : v.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.1]
      nlinarith [sq_nonneg (v.2 + 1)]
    nlinarith

end

end awesome_exams.ma127.final.y2019_spring.p3_2
