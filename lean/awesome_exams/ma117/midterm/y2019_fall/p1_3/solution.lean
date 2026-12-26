module

public import awesome_exams.ma117.midterm.y2019_fall.p1_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_3

open scoped Topology

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  let f : ℝ → ℝ := fun x => if x = -1 ∨ x = 1 then 0 else x
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    have hxne : ¬ (x = -1 ∨ x = 1) := by
      intro h
      rcases h with h | h <;> linarith [hx.1, hx.2]
    have heq : f =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hyne : ¬ (y = -1 ∨ y = 1) := by
        intro h
        rcases h with h | h <;> linarith [hy.1, hy.2]
      simp [f, hyne, id]
    have hid : DifferentiableAt ℝ id x := differentiableAt_id
    exact (hid.congr_of_eventuallyEq heq).differentiableWithinAt
  · simp [f]
  · intro c hc
    have hcne : ¬ (c = -1 ∨ c = 1) := by
      intro h
      rcases h with h | h <;> linarith [hc.1, hc.2]
    have heq : f =ᶠ[𝓝 c] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with y hy
      have hyne : ¬ (y = -1 ∨ y = 1) := by
        intro h
        rcases h with h | h <;> linarith [hy.1, hy.2]
      simp [f, hyne, id]
    rw [heq.deriv_eq]
    simp [deriv_id]

end

end awesome_exams.ma117.midterm.y2019_fall.p1_3
