module

public import awesome_exams.ma117.midterm.y2022_fall.p2_1.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_1

open Filter Topology MeasureTheory

public section

private lemma sum_sin_formula (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  let a : ℝ := Real.pi / (n : ℝ)
  have hreindex : ∑ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ))
      = ∑ i ∈ Finset.range n, Real.sin (a * (i : ℝ) + a) := by
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext k; simp [Finset.mem_Icc, Finset.mem_Ico]
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simp only [a, Nat.cast_add, Nat.cast_one]
    field_simp [hn0]
    ring
  have hmul := Real.sin_mul_sum_sin n a a
  have hn_a : (n : ℝ) * a / 2 = Real.pi / 2 := by
    simp only [a]
    field_simp [hn0]
  have harg2 : ((n : ℝ) - 1) * a / 2 + a = a / 2 + Real.pi / 2 := by
    simp only [a]
    field_simp [hn0]
    ring
  rw [hn_a, harg2, Real.sin_pi_div_two, Real.sin_add_pi_div_two, one_mul] at hmul
  -- hmul : sin (a/2) * sum_range = cos (a/2)
  have hθ : a / 2 = Real.pi / (2 * (n : ℝ)) := by
    simp only [a]
    field_simp [hn0]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hθpos : 0 < a / 2 := by
    rw [hθ]
    positivity
  have hθlt : a / 2 < Real.pi := by
    rw [hθ]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hle : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hden
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hsinθ_pos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) := by rwa [← hθ]
  have hmulθ : Real.sin (Real.pi / (2 * (n : ℝ))) *
      (∑ i ∈ Finset.range n, Real.sin (a * (i : ℝ) + a)) =
      Real.cos (Real.pi / (2 * (n : ℝ))) := by
    rw [← hθ]
    exact hmul
  rw [hreindex, eq_div_iff (ne_of_gt hsinθ_pos), mul_comm]
  exact hmulθ 

theorem p2_1 : p2_1_stmt := by
  let θ : ℕ → ℝ := fun n => Real.pi / (2 * (n : ℝ))
  have hn1_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => (Real.pi / 2) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have h := h1.const_mul (Real.pi / 2)
      simpa using h
    have heq : (fun n : ℕ => (Real.pi / 2) * ((1 : ℝ) / (n : ℝ))) =ᶠ[atTop] θ := by
      filter_upwards [hn1_ev] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
      simp only [θ]
      field_simp [hn0]
    exact Filter.Tendsto.congr' heq h2
  have hcos : Tendsto (fun n : ℕ => Real.cos (θ n)) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.comp hθ0
    simpa [Function.comp_def, Real.cos_zero] using h
  have hθ_ne : ∀ᶠ n : ℕ in atTop, θ n ≠ 0 := by
    filter_upwards [hn1_ev] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hpos : 0 < θ n := by
      simp only [θ]
      exact div_pos Real.pi_pos (mul_pos (by norm_num) hnpos)
    exact ne_of_gt hpos
  have hθNE : Tendsto θ atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hθ0, by simpa using hθ_ne⟩
  have hsin_div : Tendsto (fun n : ℕ => Real.sin (θ n) / θ n) atTop (𝓝 1) := by
    have h := Real.tendsto_sin_div_nhdsNE_zero.comp hθNE
    simpa [Function.comp_def] using h
  have hratio : Tendsto (fun n : ℕ => θ n / Real.sin (θ n)) atTop (𝓝 1) := by
    have h := hsin_div.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [inv_div] using h
  have hprod : Tendsto (fun n : ℕ => (2 / Real.pi) * Real.cos (θ n) * (θ n / Real.sin (θ n)))
      atTop (𝓝 (2 / Real.pi)) := by
    have hmul := hcos.mul hratio
    have h := hmul.const_mul (2 / Real.pi)
    simpa [mul_assoc] using h
  have hsin_theta_ne : ∀ᶠ n : ℕ in atTop, Real.sin (θ n) ≠ 0 := by
    filter_upwards [hn1_ev] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hpos : 0 < θ n := by
      simp only [θ]
      exact div_pos Real.pi_pos (mul_pos (by norm_num) hnpos)
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hle : θ n ≤ Real.pi / 2 := by
      simp only [θ]
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hden
    have hlt : θ n < Real.pi := by linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have heq : (fun n : ℕ => (2 / Real.pi) * Real.cos (θ n) * (θ n / Real.sin (θ n)))
      =ᶠ[atTop] fun n : ℕ =>
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) := by
    filter_upwards [hn1_ev, hsin_theta_ne] with n hn hsin_ne
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    have hS := sum_sin_formula n hn
    rw [hS]
    simp only [θ]
    have hsin_ne' : Real.sin (Real.pi / (2 * (n : ℝ))) ≠ 0 := by simpa [θ] using hsin_ne
    field_simp [hn0, Real.pi_ne_zero, hsin_ne']
  exact Filter.Tendsto.congr' heq hprod


end

end awesome_exams.ma117.midterm.y2022_fall.p2_1
