module

public import awesome_exams.ma103.midterm.y2023_fall.p1_1.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro m n A α hα hspan
  set β : Fin 3 → (Fin n → ℝ) :=
    ![α 0 + α 1 - α 2, α 0 + α 1 + (5 : ℝ) • α 2,
      (4 : ℝ) • α 0 + α 1 - (2 : ℝ) • α 2] with hβdef
  have b0 : β 0 = α 0 + α 1 - α 2 := rfl
  have b1 : β 1 = α 0 + α 1 + (5 : ℝ) • α 2 := rfl
  have b2 : β 2 = (4 : ℝ) • α 0 + α 1 - (2 : ℝ) • α 2 := rfl
  have hLI : LinearIndependent ℝ β := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hβsum : ∑ i, g i • β i =
        (g 0 + g 1 + 4 * g 2) • α 0 +
        (g 0 + g 1 + g 2) • α 1 +
        (-g 0 + 5 * g 1 - 2 * g 2) • α 2 := by
      rw [Fin.sum_univ_three, b0, b1, b2]
      module
    let w : Fin 3 → ℝ :=
      ![g 0 + g 1 + 4 * g 2, g 0 + g 1 + g 2, -g 0 + 5 * g 1 - 2 * g 2]
    have w0 : w 0 = g 0 + g 1 + 4 * g 2 := rfl
    have w1 : w 1 = g 0 + g 1 + g 2 := rfl
    have w2 : w 2 = -g 0 + 5 * g 1 - 2 * g 2 := rfl
    have hw : ∑ i, w i • α i = 0 := by
      rw [Fin.sum_univ_three, w0, w1, w2, ← hβsum]
      exact hg
    have hwz := Fintype.linearIndependent_iff.mp hα w hw
    have h0 := hwz 0
    have h1 := hwz 1
    have h2 := hwz 2
    rw [w0] at h0
    rw [w1] at h1
    rw [w2] at h2
    intro i
    fin_cases i
    · change g (0 : Fin 3) = 0
      linarith
    · change g (1 : Fin 3) = 0
      linarith
    · change g (2 : Fin 3) = 0
      linarith
  refine ⟨hLI, ?_⟩
  apply le_antisymm
  · rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    fin_cases j
    · change α 0 + α 1 - α 2 ∈ Submodule.span ℝ (Set.range α)
      exact Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_range_self 0))
        (Submodule.subset_span (Set.mem_range_self 1)))
        (Submodule.subset_span (Set.mem_range_self 2))
    · change α 0 + α 1 + (5 : ℝ) • α 2 ∈ Submodule.span ℝ (Set.range α)
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_range_self 0))
        (Submodule.subset_span (Set.mem_range_self 1)))
        (Submodule.smul_mem _ 5 (Submodule.subset_span (Set.mem_range_self 2)))
    · change (4 : ℝ) • α 0 + α 1 - (2 : ℝ) • α 2 ∈ Submodule.span ℝ (Set.range α)
      exact Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ 4 (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.subset_span (Set.mem_range_self 1)))
        (Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_range_self 2)))
  · rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · change α 0 ∈ Submodule.span ℝ (Set.range β)
      have e0 : α 0 = ((-7 : ℝ) / 18) • β 0 + ((1 : ℝ) / 18) • β 1 + ((1 : ℝ) / 3) • β 2 := by
        rw [b0, b1, b2]
        module
      rw [e0]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 2)))
    · change α 1 ∈ Submodule.span ℝ (Set.range β)
      have e1 : α 1 = ((11 : ℝ) / 9) • β 0 + ((1 : ℝ) / 9) • β 1 + ((-1 : ℝ) / 3) • β 2 := by
        rw [b0, b1, b2]
        module
      rw [e1]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 2)))
    · change α 2 ∈ Submodule.span ℝ (Set.range β)
      have e2 : α 2 = ((-1 : ℝ) / 6) • β 0 + ((1 : ℝ) / 6) • β 1 := by
        rw [b0, b1]
        module
      rw [e2]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))

end

end awesome_exams.ma103.midterm.y2023_fall.p1_1
