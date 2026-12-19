module

public import awesome_exams.ma101a.final.y2025_fall.p2.statement

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p2

open Set

public section

/-- 第 2 题：对 $g(x)=e^{-x}f(x)$ 用 Rolle 定理，再展开
$g'(\xi)=e^{-\xi}(f'(\xi)-f(\xi))=0$。 -/
theorem p2 : p2_stmt := by
  intro a b f hab hcont hdiff ha hb
  let g : ℝ → ℝ := fun x => Real.exp (-x) * f x
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    have hexp : Continuous (fun x : ℝ => Real.exp (-x)) :=
      Real.continuous_exp.comp continuous_neg
    exact hexp.continuousOn.mul hcont
  have hga : g a = g b := by
    simp [g, ha, hb]
  obtain ⟨ξ, hξ, hξderiv⟩ := exists_deriv_eq_zero hab hgcont hga
  have hfξ : DifferentiableAt ℝ f ξ :=
    (hdiff ξ hξ).differentiableAt (Ioo_mem_nhds hξ.1 hξ.2)
  have hexpξ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-ξ)) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-ξ) * (-1)) ξ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_id ξ).neg
    exact h1.congr_deriv (by ring)
  have hgderiv : HasDerivAt g (Real.exp (-ξ) * (deriv f ξ - f ξ)) ξ := by
    have h2 := hexpξ.mul hfξ.hasDerivAt
    convert h2 using 1
    ring
  have hzero : deriv g ξ = 0 := hξderiv
  have hprod : Real.exp (-ξ) * (deriv f ξ - f ξ) = 0 := by
    rw [← hgderiv.deriv]
    exact hzero
  have hne : Real.exp (-ξ) ≠ 0 := (Real.exp_pos (-ξ)).ne'
  have hsub : deriv f ξ - f ξ = 0 := by
    exact (mul_eq_zero.mp hprod).resolve_left hne
  exact ⟨ξ, hξ, sub_eq_zero.mp hsub⟩

end

end awesome_exams.ma101a.final.y2025_fall.p2
