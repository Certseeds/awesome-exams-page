module

public import awesome_exams.ma103.final.y2021_fall.p2.statement
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p2

open scoped Matrix

public section

private lemma T2C_apply_0 (x : Fin 3 → ℂ) : (T2C x) 0 = 2 * x 0 := by
  simp [T2C, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

private lemma T2C_apply_1 (x : Fin 3 → ℂ) : (T2C x) 1 = x 1 - x 2 := by
  simp [T2C, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  ring

private lemma T2C_apply_2 (x : Fin 3 → ℂ) : (T2C x) 2 = x 1 + x 2 := by
  simp [T2C, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

private lemma T2C_eigVec2 : T2C eigVec2 = (2 : ℂ) • eigVec2 := by
  funext i
  fin_cases i <;> simp [T2C, eigVec2, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

private lemma T2C_eigVecPlus : T2C eigVecPlus = (1 + Complex.I) • eigVecPlus := by
  funext i
  fin_cases i
  · simp [T2C, eigVecPlus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  · simp [T2C, eigVecPlus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  · simp [T2C, eigVecPlus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma T2C_eigVecMinus : T2C eigVecMinus = (1 - Complex.I) • eigVecMinus := by
  funext i
  fin_cases i
  · simp [T2C, eigVecMinus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  · simp [T2C, eigVecMinus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [T2C, eigVecMinus, matT2C, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma T2C_eigenspace_two :
    Module.End.eigenspace T2C (2 : ℂ) =
      Submodule.span ℂ ({eigVec2} : Set (Fin 3 → ℂ)) := by
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    rw [T2C_apply_0] at h0
    rw [T2C_apply_1] at h1
    rw [T2C_apply_2] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have hx2 : x 2 = 0 := by
      linear_combination (-1 / 2) * h1 + (-1 / 2) * h2
    have hx1 : x 1 = 0 := by
      linear_combination (1 / 2) * h2 + (-1 / 2) * h1
    have hxvec : x = x 0 • eigVec2 := by
      funext i
      fin_cases i <;> simp [eigVec2, hx1, hx2]
    rw [hxvec, Submodule.mem_span_singleton]
    exact ⟨x 0, rfl⟩
  · rw [Submodule.span_le]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change eigVec2 ∈ Module.End.eigenspace T2C 2
    rw [Module.End.mem_eigenspace_iff]
    exact T2C_eigVec2

private lemma T2C_eigenspace_one_add :
    Module.End.eigenspace T2C (1 + Complex.I) =
      Submodule.span ℂ ({eigVecPlus} : Set (Fin 3 → ℂ)) := by
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    rw [T2C_apply_0] at h0
    rw [T2C_apply_1] at h1
    rw [T2C_apply_2] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have h0' : (2 - (1 + Complex.I)) * x 0 = 0 := by linear_combination h0
    have hc : (2 : ℂ) - (1 + Complex.I) ≠ 0 := by
      intro hzero
      have := congrArg Complex.re hzero
      norm_num at this
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h0').resolve_left hc
    have hx2 : x 2 = -Complex.I * x 1 := by linear_combination -h1
    have hxvec : x = x 1 • eigVecPlus := by
      funext i
      fin_cases i <;> simp [eigVecPlus, hx0, hx2]
      ring
    rw [hxvec, Submodule.mem_span_singleton]
    exact ⟨x 1, rfl⟩
  · rw [Submodule.span_le]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change eigVecPlus ∈ Module.End.eigenspace T2C (1 + Complex.I)
    rw [Module.End.mem_eigenspace_iff]
    exact T2C_eigVecPlus

private lemma T2C_eigenspace_one_sub :
    Module.End.eigenspace T2C (1 - Complex.I) =
      Submodule.span ℂ ({eigVecMinus} : Set (Fin 3 → ℂ)) := by
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    rw [T2C_apply_0] at h0
    rw [T2C_apply_1] at h1
    rw [T2C_apply_2] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have h0' : (2 - (1 - Complex.I)) * x 0 = 0 := by linear_combination h0
    have hc : (2 : ℂ) - (1 - Complex.I) ≠ 0 := by
      intro hzero
      have := congrArg Complex.re hzero
      norm_num at this
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h0').resolve_left hc
    have hx2 : x 2 = Complex.I * x 1 := by linear_combination -h1
    have hxvec : x = x 1 • eigVecMinus := by
      funext i
      fin_cases i <;> simp [eigVecMinus, hx0, hx2]
      ring
    rw [hxvec, Submodule.mem_span_singleton]
    exact ⟨x 1, rfl⟩
  · rw [Submodule.span_le]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change eigVecMinus ∈ Module.End.eigenspace T2C (1 - Complex.I)
    rw [Module.End.mem_eigenspace_iff]
    exact T2C_eigVecMinus

private lemma eigVec2_ne_zero : eigVec2 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [eigVec2] at h0

private lemma eigVecPlus_ne_zero : eigVecPlus ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [eigVecPlus] at h1

private lemma eigVecMinus_ne_zero : eigVecMinus ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [eigVecMinus] at h1

private lemma span_eigVec2_ne_bot :
    Submodule.span ℂ ({eigVec2} : Set (Fin 3 → ℂ)) ≠ ⊥ := by
  intro hbot
  have hmem : eigVec2 ∈ Submodule.span ℂ ({eigVec2} : Set (Fin 3 → ℂ)) :=
    Submodule.subset_span (by simp)
  rw [hbot] at hmem
  exact eigVec2_ne_zero (by simpa using hmem)

private lemma span_eigVecPlus_ne_bot :
    Submodule.span ℂ ({eigVecPlus} : Set (Fin 3 → ℂ)) ≠ ⊥ := by
  intro hbot
  have hmem : eigVecPlus ∈ Submodule.span ℂ ({eigVecPlus} : Set (Fin 3 → ℂ)) :=
    Submodule.subset_span (by simp)
  rw [hbot] at hmem
  exact eigVecPlus_ne_zero (by simpa using hmem)

private lemma span_eigVecMinus_ne_bot :
    Submodule.span ℂ ({eigVecMinus} : Set (Fin 3 → ℂ)) ≠ ⊥ := by
  intro hbot
  have hmem : eigVecMinus ∈ Submodule.span ℂ ({eigVecMinus} : Set (Fin 3 → ℂ)) :=
    Submodule.subset_span (by simp)
  rw [hbot] at hmem
  exact eigVecMinus_ne_zero (by simpa using hmem)

theorem p2_a : p2_a_stmt := by
  refine ⟨T2C_eigenspace_two, T2C_eigenspace_one_add, T2C_eigenspace_one_sub, ?_⟩
  intro μ
  constructor
  · intro hμ
    obtain ⟨x, hxmem, hxne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hxmem
    have h0 := congrFun hxmem 0
    have h1 := congrFun hxmem 1
    have h2 := congrFun hxmem 2
    rw [T2C_apply_0] at h0
    rw [T2C_apply_1] at h1
    rw [T2C_apply_2] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    by_cases hx1 : x 1 = 0
    · have hx2 : x 2 = 0 := by
        have h := h1
        rw [hx1, mul_zero] at h
        simpa using h
      have hx0ne : x 0 ≠ 0 := by
        intro hx0
        apply hxne
        funext i
        fin_cases i <;> simp [hx0, hx1, hx2]
      have hmul : (2 - μ) * x 0 = 0 := by linear_combination h0
      have hμeq : 2 - μ = 0 := (mul_eq_zero.mp hmul).resolve_right hx0ne
      exact Or.inl (sub_eq_zero.mp hμeq).symm
    · have hx2 : x 2 = (1 - μ) * x 1 := by linear_combination -h1
      have hquad : (μ ^ 2 - 2 * μ + 2) * x 1 = 0 := by
        have h2' := h2
        rw [hx2] at h2'
        linear_combination h2'
      have hquad0 : μ ^ 2 - 2 * μ + 2 = 0 := (mul_eq_zero.mp hquad).resolve_right hx1
      have hfac : (μ - (1 + Complex.I)) * (μ - (1 - Complex.I)) = 0 := by
        have hf : (μ - (1 + Complex.I)) * (μ - (1 - Complex.I)) = μ ^ 2 - 2 * μ + 2 := by
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hf, hquad0]
      rcases mul_eq_zero.mp hfac with hfac1 | hfac2
      · exact Or.inr (Or.inl (sub_eq_zero.mp hfac1))
      · exact Or.inr (Or.inr (sub_eq_zero.mp hfac2))
  · intro hdisj
    rcases hdisj with hμ | hμ | hμ
    · rw [hμ, Module.End.hasEigenvalue_iff, T2C_eigenspace_two]
      exact span_eigVec2_ne_bot
    · rw [hμ, Module.End.hasEigenvalue_iff, T2C_eigenspace_one_add]
      exact span_eigVecPlus_ne_bot
    · rw [hμ, Module.End.hasEigenvalue_iff, T2C_eigenspace_one_sub]
      exact span_eigVecMinus_ne_bot

theorem p2_b : p2_b_stmt := by
  constructor
  · rw [Matrix.det_fin_three]
    simp [jordanBasisMatrix2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matT2C, jordanBasisMatrix2, jordanForm2, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals ring_nf
    all_goals simp [Complex.I_sq]
    all_goals ring

private lemma matT2R_sq : matT2R ^ 2 = !![4, 0, 0; 0, 0, -2; 0, 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT2R, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals norm_num

private lemma matT2R_cube : matT2R ^ 3 = !![8, 0, 0; 0, -2, -2; 0, 2, -2] := by
  change matT2R ^ (2 + 1) = !![8, 0, 0; 0, -2, -2; 0, 2, -2]
  rw [pow_succ, matT2R_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT2R, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

private lemma minPoly2_eq : minPoly2 =
    Polynomial.X ^ 3 + (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2) +
      Polynomial.C (6 : ℝ) * Polynomial.X - Polynomial.C (4 : ℝ)) := by
  rw [minPoly2]
  ring

private lemma minPoly2_monic : minPoly2.Monic := by
  rw [minPoly2_eq]
  apply Polynomial.monic_X_pow_add
  have h : (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2) +
      Polynomial.C (6 : ℝ) * Polynomial.X - Polynomial.C (4 : ℝ)).degree ≤ 2 := by
    compute_degree
  exact h.trans_lt (by norm_num)

private lemma minPoly2_deg : minPoly2.degree = 3 := by
  rw [minPoly2_eq]
  have h : (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2) +
      Polynomial.C (6 : ℝ) * Polynomial.X - Polynomial.C (4 : ℝ)).degree < 3 := by
    have h2 : (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2) +
        Polynomial.C (6 : ℝ) * Polynomial.X - Polynomial.C (4 : ℝ)).degree ≤ 2 := by
      compute_degree
    exact h2.trans_lt (by norm_num)
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow 3
  · simpa [Polynomial.degree_X_pow] using h

private lemma aeval_matT2R_minPoly2 : Polynomial.aeval matT2R minPoly2 = 0 := by
  rw [minPoly2]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [matT2R_cube, matT2R_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matT2R, Matrix.algebraMap_eq_diagonal]
  all_goals norm_num

private lemma matT2R_powers_li :
    LinearIndependent ℝ (fun i : Fin 3 => matT2R ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hc
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hc
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hc
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one] at h00 h11 h12
  rw [matT2R_sq] at h00 h11 h12
  simp [matT2R, Matrix.add_apply, Matrix.smul_apply] at h00 h11 h12
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

theorem p2_c : p2_c_stmt := by
  change minpoly ℝ T2R = minPoly2
  rw [T2R, ← Matrix.toLin'_apply', Matrix.minpoly_toLin']
  exact minpoly.eq_of_linearIndependent ℝ matT2R minPoly2_monic aeval_matT2R_minPoly2
    3 minPoly2_deg matT2R_powers_li

theorem p2_d : p2_d_stmt := by
  change LinearMap.trace ℝ (Fin 3 → ℝ) T2R = 4
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)) T2R]
  simp [T2R, matT2R, Matrix.trace_fin_three]
  norm_num

theorem p2_e : p2_e_stmt := by
  change LinearMap.det T2R = 4
  rw [T2R, ← Matrix.toLin'_apply']
  rw [LinearMap.det_toLin']
  rw [Matrix.det_fin_three]
  simp [matT2R]
  norm_num

theorem p2 : p2_stmt := ⟨p2_a, p2_b, p2_c, p2_d, p2_e⟩

end

end awesome_exams.ma103.final.y2021_fall.p2
