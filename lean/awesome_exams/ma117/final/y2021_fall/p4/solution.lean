module

public import awesome_exams.ma117.final.y2021_fall.p4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p4

public section

private lemma hasDerivAt_log_sq (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun z : ℝ => Real.log z ^ 2) (2 * Real.log x * x⁻¹) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have h := hlog.pow 2
  convert h using 1
  ring

theorem p4 : p4_stmt := by
  constructor
  · intro C
    unfold IsSolution4
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hsq := hasDerivAt_log_sq x hx0
    have hxmul : HasDerivAt (fun z : ℝ => z * Real.log z ^ 2)
        (1 * Real.log x ^ 2 + x * (2 * Real.log x * x⁻¹)) x :=
      (hasDerivAt_id x).mul hsq
    have hlin : HasDerivAt (fun z : ℝ => C * z) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    change HasDerivAt (fun z : ℝ => z * Real.log z ^ 2 + C * z)
      (p4Family C x / x + 2 * Real.log x) x
    convert hxmul.add hlin using 1
    simp only [p4Family]
    field_simp [hx0]
    ring
  · intro y hy
    let g : ℝ → ℝ := fun x => y x / x - (Real.log x) ^ 2
    have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.ne'
      have hyx : HasDerivAt y (y x / x + 2 * Real.log x) x := hy x hx
      have hid : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
      have hdiv : HasDerivAt (fun z : ℝ => y z / z)
          (((y x / x + 2 * Real.log x) * x - y x * 1) / x ^ 2) x := hyx.div hid hx0
      have hsq : HasDerivAt (fun z : ℝ => Real.log z ^ 2) (2 * Real.log x * x⁻¹) x :=
        hasDerivAt_log_sq x hx0
      have hsub := hdiv.sub hsq
      have hv : (((y x / x + 2 * Real.log x) * x - y x * 1) / x ^ 2 -
          2 * Real.log x * x⁻¹) = 0 := by
        field_simp [hx0]
        ring
      have hsub0 : HasDerivAt (fun z : ℝ => y z / z - Real.log z ^ 2) 0 x := by
        rw [hv] at hsub
        convert hsub using 1
      simpa [g] using hsub0
    have hgdiff : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)) := by
      intro x hx
      exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
    have hderivzero : Set.EqOn (deriv g) 0 (Set.Ioi (0 : ℝ)) := by
      intro x hx
      exact (hg_deriv x hx).deriv
    obtain ⟨C, hC⟩ :=
      IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hgdiff hderivzero
    refine ⟨C, ?_⟩
    intro x hx
    have hgx : g x = C := hC x hx
    simp only [g] at hgx
    have hx0 : x ≠ 0 := hx.ne'
    have : y x / x - Real.log x ^ 2 = C := hgx
    field_simp [hx0] at this
    simp only [p4Family]
    linarith

end

end awesome_exams.ma117.final.y2021_fall.p4
