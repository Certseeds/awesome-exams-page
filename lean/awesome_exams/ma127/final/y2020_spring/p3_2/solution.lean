module

public import awesome_exams.ma127.final.y2020_spring.p3_2.statement

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p3_2

public section

theorem p3_2 : p3_2_stmt := by
  let p0 : Fin 3 → ℝ := ![1, 1, 1]
  let π0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let π1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let π2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  refine ⟨π0 - π1, ?_, ?_⟩
  · have h0 : HasFDerivAt (fun p : Fin 3 → ℝ => p 0) π0 p0 := π0.hasFDerivAt
    have h1 : HasFDerivAt (fun p : Fin 3 → ℝ => p 1) π1 p0 := π1.hasFDerivAt
    have h2 : HasFDerivAt (fun p : Fin 3 → ℝ => p 2) π2 p0 := π2.hasFDerivAt
    have hlog0 : HasFDerivAt (fun p : Fin 3 → ℝ => Real.log (p 0)) π0 p0 := by
      have h := (Real.hasDerivAt_log (by simp [p0] : p0 0 ≠ 0)).comp_hasFDerivAt p0 h0
      simpa [p0, Function.comp_def] using h
    have hlog1 : HasFDerivAt (fun p : Fin 3 → ℝ => Real.log (p 1)) π1 p0 := by
      have h := (Real.hasDerivAt_log (by simp [p0] : p0 1 ≠ 0)).comp_hasFDerivAt p0 h1
      simpa [p0, Function.comp_def] using h
    have hlogdiff : HasFDerivAt (fun p : Fin 3 → ℝ => Real.log (p 0) - Real.log (p 1))
        (π0 - π1) p0 :=
      hlog0.sub hlog1
    have hinv2 : HasFDerivAt (fun p : Fin 3 → ℝ => 1 / p 2) (-π2) p0 := by
      have h := (hasDerivAt_inv (by simp [p0] : p0 2 ≠ 0)).comp_hasFDerivAt p0 h2
      simpa [p0, Function.comp_def, one_div] using h
    have hmul : HasFDerivAt
        (fun p : Fin 3 → ℝ => (1 / p 2) * (Real.log (p 0) - Real.log (p 1)))
        (π0 - π1) p0 := by
      have h := hinv2.mul hlogdiff
      simpa [p0, Pi.mul_def] using h
    have hexp : HasFDerivAt
        (fun p : Fin 3 → ℝ => Real.exp ((1 / p 2) * (Real.log (p 0) - Real.log (p 1))))
        (π0 - π1) p0 := by
      have h := (Real.hasDerivAt_exp
        ((1 / p0 2) * (Real.log (p0 0) - Real.log (p0 1)))).comp_hasFDerivAt p0 hmul
      simpa [p0, Function.comp_def] using h
    have heq : f3_2 =ᶠ[nhds p0]
        fun p : Fin 3 → ℝ => Real.exp ((1 / p 2) * (Real.log (p 0) - Real.log (p 1))) := by
      have hp0 : ∀ᶠ p : Fin 3 → ℝ in nhds p0, 0 < p 0 :=
        (continuous_apply (0 : Fin 3)).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (by simp [p0]))
      have hp1 : ∀ᶠ p : Fin 3 → ℝ in nhds p0, 0 < p 1 :=
        (continuous_apply (1 : Fin 3)).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (by simp [p0]))
      filter_upwards [hp0, hp1] with p hpx hpy
      dsimp [f3_2]
      rw [Real.rpow_def_of_pos (div_pos hpx hpy), Real.log_div hpx.ne' hpy.ne', mul_comm]
    exact hexp.congr_of_eventuallyEq heq
  · intro dx dy dz
    simp [π0, π1]

end

end awesome_exams.ma127.final.y2020_spring.p3_2
