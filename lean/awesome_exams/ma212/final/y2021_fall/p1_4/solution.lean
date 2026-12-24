module

public import awesome_exams.ma212.final.y2021_fall.p1_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p1_4

open MeasureTheory ProbabilityTheory

public section

theorem p1_4 : p1_4_stmt := by
  intro σ hσ n hn Ω _ P hP X hIndep hLaw
  let v : NNReal := normalVariance σ
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hmem0 : ∀ i : ℕ, MemLp (X i) 2 P := by
    intro i
    exact (hLaw i).memLp (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  have hmeanXi : ∀ i : ℕ, (∫ ω, X i ω ∂P) = 0 := by
    intro i
    rw [(hLaw i).integral_eq, integral_id_gaussianReal]
  have hvarXi : ∀ i : ℕ, variance (X i) P = σ ^ 2 := by
    intro i
    rw [(hLaw i).variance_eq, variance_id_gaussianReal]
    exact hv
  have hpair : ∀ i : ℕ, IndepFun (X (i + 1)) (X i) P := by
    intro i
    exact hIndep.indepFun (by omega : i + 1 ≠ i)
  have hD_memLp : ∀ i : ℕ, MemLp (fun ω : Ω => X (i + 1) ω - X i ω) 2 P := by
    intro i
    exact (hmem0 (i + 1)).sub (hmem0 i)
  have hD_mean : ∀ i : ℕ, (∫ ω, X (i + 1) ω - X i ω ∂P) = 0 := by
    intro i
    have hi1 : Integrable (X (i + 1)) P := (hmem0 (i + 1)).integrable one_le_two
    have hi : Integrable (X i) P := (hmem0 i).integrable one_le_two
    rw [integral_sub hi1 hi, hmeanXi (i + 1), hmeanXi i]
    ring
  have hD_sq : ∀ i : ℕ, (∫ ω, (X (i + 1) ω - X i ω) ^ 2 ∂P) = (2 : ℝ) * σ ^ 2 := by
    intro i
    have hvar : variance (fun ω : Ω => X (i + 1) ω - X i ω) P = (2 : ℝ) * σ ^ 2 := by
      rw [variance_fun_sub (hmem0 (i + 1)) (hmem0 i)]
      rw [IndepFun.covariance_eq_zero (hpair i) (hmem0 (i + 1)) (hmem0 i)]
      rw [hvarXi (i + 1), hvarXi i]
      ring
    have h := variance_of_integral_eq_zero (μ := P)
      (X := fun ω : Ω => X (i + 1) ω - X i ω)
      (hD_memLp i).aemeasurable (hD_mean i)
    rw [← h, hvar]
  have hInt_diff : (∫ ω, diffSum n X ω ∂P) =
      ∑ i ∈ Finset.range (n - 1), (2 : ℝ) * σ ^ 2 := by
    unfold diffSum
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => hD_sq i
    · intro i _
      exact (hD_memLp i).integrable_sq
  have hInt_main : (∫ ω, diffSum n X ω ∂P) = (2 * (n : ℝ) - 2) * σ ^ 2 := by
    rw [hInt_diff]
    have hsum_const : (∑ i ∈ Finset.range (n - 1), (2 : ℝ) * σ ^ 2) =
        ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) * σ ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_const]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hcast]
    ring
  constructor
  · exact hInt_main
  · intro k hk
    rw [integral_const_mul] at hk
    rw [hInt_main] at hk
    have hσ2ne : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
    have h2nne : 2 * (n : ℝ) - 2 ≠ 0 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hk_eq : k * (2 * (n : ℝ) - 2) = 1 := by
      have hk' : (k * (2 * (n : ℝ) - 2)) * σ ^ 2 = σ ^ 2 := by
        rw [mul_assoc]
        exact hk
      have hdiv := congrArg (fun x : ℝ => x / σ ^ 2) hk'
      field_simp [hσ2ne] at hdiv
      have hnorm : k * 2 * ((n : ℝ) - 1) = k * (2 * (n : ℝ) - 2) := by ring
      rw [← hnorm]
      exact hdiv
    exact eq_inv_of_mul_eq_one_left hk_eq

end

end awesome_exams.ma212.final.y2021_fall.p1_4
