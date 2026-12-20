module

public import awesome_exams.ma103.final.y2022_fall.p1_4.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p1_4

open scoped Matrix

public section

theorem p1_4 : p1_4_stmt := by
  intro γ
  constructor
  · rintro ⟨hα, hβ⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hα hβ
    obtain ⟨c, hc⟩ := hα
    obtain ⟨d, hd⟩ := hβ
    have hc0 : c 0 + c 1 * 2 = γ 0 := by
      have := congrFun hc 0
      simpa [Fin.sum_univ_two, alphas, alpha1, alpha2] using this
    have hc1 : c 0 * 2 + c 1 = γ 1 := by
      have := congrFun hc 1
      simpa [Fin.sum_univ_two, alphas, alpha1, alpha2] using this
    have hc2 : c 0 * 3 + c 1 = γ 2 := by
      have := congrFun hc 2
      simpa [Fin.sum_univ_two, alphas, alpha1, alpha2] using this
    have hd0 : d 0 * 2 + d 1 = γ 0 := by
      have := congrFun hd 0
      simpa [Fin.sum_univ_two, betas, beta1, beta2] using this
    have hd1 : d 0 * 5 = γ 1 := by
      have := congrFun hd 1
      simpa [Fin.sum_univ_two, betas, beta1, beta2] using this
    have hd2 : d 0 * 9 + d 1 = γ 2 := by
      have := congrFun hd 2
      simpa [Fin.sum_univ_two, betas, beta1, beta2] using this
    refine ⟨d 0, ?_⟩
    ext i
    fin_cases i <;> simp [vA] <;> nlinarith
  · rintro ⟨k, rfl⟩
    constructor
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![3 * k, -k], ?_⟩
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two, alphas, alpha1, alpha2, vA] <;> ring
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![k, -k], ?_⟩
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two, betas, beta1, beta2, vA] <;> ring

end

end awesome_exams.ma103.final.y2022_fall.p1_4
