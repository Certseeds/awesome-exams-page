module

public import awesome_exams.ma103.midterm.y2024_fall.p5.statement
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p5

@[expose] public section

theorem p5_a : p5_a_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_two, v1, v2] at h1 h2
    fin_cases i <;> simp_all
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x hx
      rcases hx with ⟨i, rfl⟩
      fin_cases i <;> simp [V, sumLin, LinearMap.mem_ker, v1, v2]
    · intro x hx
      have hx0 : x 0 + x 1 + x 2 = 0 := by
        simpa [V, sumLin, LinearMap.mem_ker] using hx
      have heq : x = (x 1) • v1 + (x 2) • v2 := by
        ext j
        fin_cases j <;> simp [v1, v2]
        linarith
      rw [heq]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact ⟨0, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact ⟨1, rfl⟩))

theorem p5_b : p5_b_stmt := by
  intro c₁ c₂
  ext i
  fin_cases i <;> simp [Tmap, matA5, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1, v2]
  ring

theorem p5_c : p5_c_stmt := by
  intro v hv heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  simp [Tmap] at h0 h1 h2
  linarith

end

end awesome_exams.ma103.midterm.y2024_fall.p5
