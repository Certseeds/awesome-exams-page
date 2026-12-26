module

public import awesome_exams.ma103.midterm.y2024_fall.p6.statement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p6

@[expose] public section

private lemma p6_bi_mem : B1 ∈ U ∧ B2 ∈ U ∧ B3 ∈ U := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [U, LinearMap.mem_ker, commLin, LinearMap.coe_mk, AddHom.coe_mk] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matA, B1, B2, B3]

theorem p6_a : p6_a_stmt := by
  exact ⟨U.zero_mem, fun X Y hX hY => ⟨U.add_mem hX hY, fun c => U.smul_mem c hX⟩⟩

theorem p6_b : p6_b_stmt := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h01 := congrFun (congrFun hg 0) 1
    have h11 := congrFun (congrFun hg 1) 1
    have h22 := congrFun (congrFun hg 2) 2
    simp [Fin.sum_univ_three, Matrix.smul_apply, B1, B2, B3] at h01 h11 h22
    have hg2 : g 2 = 0 := by linarith
    fin_cases i <;> simp_all
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro X hX
      rcases hX with ⟨i, rfl⟩
      fin_cases i
      · exact p6_bi_mem.1
      · exact p6_bi_mem.2.1
      · exact p6_bi_mem.2.2
    · intro B hB
      have hcomm : matA * B - B * matA = 0 := by
        simpa [U, LinearMap.mem_ker, commLin] using hB
      have he (i j : Fin 3) : (matA * B) i j = (B * matA) i j := by
        simpa [sub_eq_zero] using congrArg (fun M => M i j) hcomm
      have e00 := he 0 0
      have e01 := he 0 1
      have e02 := he 0 2
      have e10 := he 1 0
      have e11 := he 1 1
      have e12 := he 1 2
      have e20 := he 2 0
      have e21 := he 2 1
      have e22 := he 2 2
      simp [matA, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22
      have hstruct : B = (B 0 2) • B1 + (B 1 1) • B2 + (B 1 2) • B3 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B1, B2, B3] <;> linarith
      rw [hstruct]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact ⟨0, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact ⟨1, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by exact ⟨2, rfl⟩))

theorem p6_c : p6_c_stmt := by
  change Module.finrank ℝ U = 3
  rw [← p6_b.2]
  simpa using Module.finrank_eq_card_basis (Module.Basis.span p6_b.1)

end

end awesome_exams.ma103.midterm.y2024_fall.p6
