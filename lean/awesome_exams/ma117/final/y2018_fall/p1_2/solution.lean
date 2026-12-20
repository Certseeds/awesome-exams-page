module

public import awesome_exams.ma117.final.y2018_fall.p1_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p1_2

open Filter
open scoped Topology

public section

/-- 反例：$f(0)=2$，对 $x\neq0$ 取 $f(x)=1+x^2$。 -/
private noncomputable def counterexample2 (x : ℝ) : ℝ :=
  if x = 0 then 2 else 1 + x ^ 2

theorem p1_2 : p1_2_stmt := by
  intro h
  have hgt : ∀ x : ℝ, 1 < counterexample2 x := by
    intro x
    by_cases hx : x = 0
    · simp [counterexample2, hx]
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      simp [counterexample2, hx]
      linarith
  have hfeq : counterexample2 =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => 1 + x ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    simp [counterexample2, hx0]
  have hcont : Tendsto (fun x : ℝ => 1 + x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto counterexample2 (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    (tendsto_congr' hfeq).2 hcont
  obtain ⟨L, hL, h1L⟩ := h counterexample2 hgt ⟨1, hlim⟩
  have hEq : L = 1 := tendsto_nhds_unique hL hlim
  linarith

end

end awesome_exams.ma117.final.y2018_fall.p1_2
