module

public import awesome_exams.ma127.final.y2023_spring.p2_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p2_4

open Filter
open scoped Topology

public section

private lemma deriv_x24 (t : ℝ) (ht : t ≠ 0) :
    deriv x24 t = 2 + 2 * Real.log t * t⁻¹ := by
  unfold x24
  have hlog : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht
  have hsq : HasDerivAt (fun s : ℝ => (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
    convert hlog.pow 2 using 1
    ring
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := hlin.add hsq
  convert h.deriv using 1

private lemma deriv_y24 (t : ℝ) (ht : t ≠ 0) :
    deriv y24 t = 2 * (t + Real.log t) * (1 + t⁻¹) := by
  unfold y24
  have hlog : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hsum : HasDerivAt (fun s : ℝ => s + Real.log s) (1 + t⁻¹) t := hid.add hlog
  have hpow := hsum.pow 2
  convert hpow.deriv using 1
  ring

private lemma dyDx24_eventually :
    ∀ᶠ s in 𝓝 (1 : ℝ), dyDx24 s = s + 1 := by
  have hcont : ContinuousAt (fun s : ℝ => s + Real.log s) 1 :=
    continuousAt_id.add (Real.continuousAt_log one_ne_zero)
  have hpos : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s + Real.log s := by
    apply hcont.tendsto.eventually
    apply isOpen_Ioi.mem_nhds
    simp
  have hne : ∀ᶠ s in 𝓝 (1 : ℝ), s ≠ 0 := by
    apply isClosed_singleton.isOpen_compl.mem_nhds
    norm_num
  filter_upwards [hpos, hne] with s hsp hsn
  unfold dyDx24
  rw [deriv_y24 s hsn, deriv_x24 s hsn]
  have hsp' : s + Real.log s ≠ 0 := hsp.ne'
  field_simp [hsn, hsp']

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt d2yDx224
  have hderiv : deriv (fun s : ℝ => dyDx24 s) 1 = 1 := by
    rw [Filter.EventuallyEq.deriv_eq dyDx24_eventually]
    simp
  have hdx : deriv x24 1 = 2 := by
    rw [deriv_x24 1 one_ne_zero]
    norm_num
  rw [hderiv, hdx]

end

end awesome_exams.ma127.final.y2023_spring.p2_4
