module

public import awesome_exams.ma102a.midterm.y2021_spring.p8.statement

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p8

public section

private lemma sphereN_isClosed (n : ℕ) (a : ℝ) : IsClosed (sphereN n a) := by
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, x i ^ 2) := by
    fun_prop
  exact isClosed_singleton.preimage hcont

private lemma sphereN_isCompact (n : ℕ) (a : ℝ) (ha : 0 < a) : IsCompact (sphereN n a) := by
  have hsub : sphereN n a ⊆ Metric.closedBall (0 : Fin n → ℝ) a := by
    intro x hx
    have hx' : ∑ i : Fin n, x i ^ 2 = a ^ 2 := hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_of_lt ha)]
    intro i
    have hle : x i ^ 2 ≤ a ^ 2 := by
      rw [← hx']
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  exact (isCompact_closedBall (0 : Fin n → ℝ) a).of_isClosed_subset
    (sphereN_isClosed n a) hsub

private lemma sphereN_nonempty (n : ℕ) (hn : 0 < n) (a : ℝ) : (sphereN n a).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hn⟩ then a else 0, ?_⟩
  change ∑ i : Fin n, (if i = ⟨0, hn⟩ then a else 0) ^ 2 = a ^ 2
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    simp at h

private noncomputable def circ (a t : ℝ) : Fin 2 → ℝ :=
  ![a * Real.cos t, a * Real.sin t]

private lemma circ_continuous (a : ℝ) : Continuous (circ a) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t : ℝ => a * Real.cos t)
    exact continuous_const.mul Real.continuous_cos
  · change Continuous (fun t : ℝ => a * Real.sin t)
    exact continuous_const.mul Real.continuous_sin

private lemma circ_mem (a t : ℝ) : circ a t ∈ sphereN 2 a := by
  change ∑ i : Fin 2, circ a t i ^ 2 = a ^ 2
  rw [Fin.sum_univ_two]
  simp only [circ, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq t]

private lemma circ_two_pi (a s : ℝ) : circ a (s + 2 * Real.pi) = circ a s := by
  funext i
  fin_cases i <;> simp [circ, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma exists_circ_param {a : ℝ} (ha : 0 < a) {u : Fin 2 → ℝ}
    (hu : u ∈ sphereN 2 a) : ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circ a t = u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 = a ^ 2 := by
    have h : ∑ i : Fin 2, u i ^ 2 = a ^ 2 := hu
    rwa [Fin.sum_univ_two] at h
  let z : ℂ := ⟨u 0, u 1⟩
  have hzre : z.re = u 0 := rfl
  have hzim : z.im = u 1 := rfl
  have hnorm : ‖z‖ = a := by
    have h1 : ‖z‖ ^ 2 = a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change u 0 * u 0 + u 1 * u 1 = a ^ 2
      nlinarith [hu']
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hnorm
    simp at hnorm
    linarith
  set α := Complex.arg z with hαdef
  have hαmem : α ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hcos : Real.cos α = u 0 / a := by
    rw [Complex.cos_arg hz0, hnorm, hzre]
  have hsin : Real.sin α = u 1 / a := by
    rw [Complex.sin_arg, hnorm, hzim]
  have ha' := ha.ne'
  have hmul0 : a * (u 0 / a) = u 0 := mul_div_cancel₀ _ ha'
  have hmul1 : a * (u 1 / a) = u 1 := mul_div_cancel₀ _ ha'
  by_cases hα : 0 ≤ α
  · refine ⟨α, ⟨hα, by linarith [hαmem.2, Real.pi_pos]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [circ, hcos, hsin, hmul0, hmul1]
  · refine ⟨α + 2 * Real.pi,
      ⟨by linarith [hαmem.1], by linarith [hαmem.2, Real.pi_pos]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [circ, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin,
      hmul0, hmul1]

theorem p8_1 : p8_1_stmt := by
  intro n hn a ha f hf
  have hc := sphereN_isCompact n a ha
  have hne := sphereN_nonempty n hn a
  obtain ⟨xM, hxM, hmax⟩ := hc.exists_isMaxOn hne hf
  obtain ⟨xm, hxm, hmin⟩ := hc.exists_isMinOn hne hf
  exact ⟨xM, hxM, xm, hxm, fun x hx => hmax hx, fun x hx => hmin hx⟩

theorem p8_2 : p8_2_stmt := by
  intro a ha f hf xM xm hxM hxm _ _ hlt η hη
  obtain ⟨α, ⟨hα0, hα1⟩, hαeq⟩ := exists_circ_param ha hxM
  obtain ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩ := exists_circ_param ha hxm
  have hαβ : α ≠ β := by
    intro h
    rw [← h, hαeq] at hβeq
    rw [hβeq] at hlt
    exact lt_irrefl _ hlt
  set s := min α β with hs_def
  set t := max α β with ht_def
  have hst : s < t := by
    rcases lt_or_gt_of_ne hαβ with h' | h'
    · rw [hs_def, ht_def, min_eq_left h'.le, max_eq_right h'.le]
      exact h'
    · rw [hs_def, ht_def, min_eq_right h'.le, max_eq_left h'.le]
      exact h'
  have hst_le : s ≤ t := hst.le
  have hs0 : 0 ≤ s := le_min hα0 hβ0
  have ht1 : t < 2 * Real.pi := max_lt hα1 hβ1
  have hst2 : t ≤ s + 2 * Real.pi := by linarith
  have hpts : (circ a s = xm ∧ circ a t = xM) ∨
      (circ a s = xM ∧ circ a t = xm) := by
    rcases lt_or_gt_of_ne hαβ with h' | h'
    · right
      rw [hs_def, ht_def, min_eq_left h'.le, max_eq_right h'.le]
      exact ⟨hαeq, hβeq⟩
    · left
      rw [hs_def, ht_def, min_eq_right h'.le, max_eq_left h'.le]
      exact ⟨hβeq, hαeq⟩
  have hcont1 : ContinuousOn (fun r => f (circ a r)) (Set.Icc s t) :=
    hf.comp (circ_continuous a).continuousOn (fun r _ => circ_mem a r)
  have hcont2 : ContinuousOn (fun r => f (circ a r))
      (Set.Icc t (s + 2 * Real.pi)) :=
    hf.comp (circ_continuous a).continuousOn (fun r _ => circ_mem a r)
  have hiv1 : ∃ r₁ ∈ Set.Icc s t, f (circ a r₁) = η := by
    rcases hpts with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hmem : η ∈ Set.Icc (f (circ a s)) (f (circ a t)) := by
        rw [hs, ht]
        exact ⟨hη.1.le, hη.2.le⟩
      obtain ⟨r₁, hr₁, hfr₁⟩ := intermediate_value_Icc hst_le hcont1 hmem
      exact ⟨r₁, hr₁, hfr₁⟩
    · have hmem : η ∈ Set.Icc (f (circ a t)) (f (circ a s)) := by
        rw [hs, ht]
        exact ⟨hη.1.le, hη.2.le⟩
      obtain ⟨r₁, hr₁, hfr₁⟩ := intermediate_value_Icc' hst_le hcont1 hmem
      exact ⟨r₁, hr₁, hfr₁⟩
  have hEnd : f (circ a (s + 2 * Real.pi)) = f (circ a s) := by rw [circ_two_pi]
  have hiv2 : ∃ r₂ ∈ Set.Icc t (s + 2 * Real.pi), f (circ a r₂) = η := by
    rcases hpts with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hmem : η ∈ Set.Icc (f (circ a (s + 2 * Real.pi))) (f (circ a t)) := by
        rw [hEnd, hs, ht]
        exact ⟨hη.1.le, hη.2.le⟩
      obtain ⟨r₂, hr₂, hfr₂⟩ := intermediate_value_Icc' hst2 hcont2 hmem
      exact ⟨r₂, hr₂, hfr₂⟩
    · have hmem : η ∈ Set.Icc (f (circ a t)) (f (circ a (s + 2 * Real.pi))) := by
        rw [hEnd, hs, ht]
        exact ⟨hη.1.le, hη.2.le⟩
      obtain ⟨r₂, hr₂, hfr₂⟩ := intermediate_value_Icc hst2 hcont2 hmem
      exact ⟨r₂, hr₂, hfr₂⟩
  obtain ⟨r₁, hr₁, hfr₁⟩ := hiv1
  obtain ⟨r₂, hr₂, hfr₂⟩ := hiv2
  refine ⟨circ a r₁, circ_mem a r₁, circ a r₂, circ_mem a r₂, ?_, hfr₁, hfr₂⟩
  intro heq
  have hcos : Real.cos r₁ = Real.cos r₂ := by
    have h0 := congrFun heq 0
    simp only [circ, Matrix.cons_val_zero] at h0
    exact mul_left_cancel₀ (ne_of_gt ha) h0
  have hsin : Real.sin r₁ = Real.sin r₂ := by
    have h1 := congrFun heq 1
    simp only [circ, Matrix.cons_val_one] at h1
    exact mul_left_cancel₀ (ne_of_gt ha) h1
  have hcosub : Real.cos (r₁ - r₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.cos_sq_add_sin_sq r₂]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (r₁ - r₂)).mp hcosub
  have hr1s : s ≤ r₁ := hr₁.1
  have hr1t : r₁ ≤ t := hr₁.2
  have hr2t : t ≤ r₂ := hr₂.1
  have hr2s : r₂ ≤ s + 2 * Real.pi := hr₂.2
  have hn' : (n : ℝ) * (2 * Real.pi) = r₁ - r₂ := hn
  have hlow : (-1 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) := by
    nlinarith [Real.pi_pos]
  have hhigh : (n : ℝ) * (2 * Real.pi) ≤ 0 := by nlinarith
  have hn1 : (-1 : ℝ) ≤ n := by nlinarith [Real.pi_pos]
  have hn2 : (n : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
  have hn1' : (-1 : ℤ) ≤ n := by exact_mod_cast hn1
  have hn2' : n ≤ (0 : ℤ) := by exact_mod_cast hn2
  have hncases : n = 0 ∨ n = -1 := by omega
  rcases hncases with rfl | rfl
  · norm_num at hn
    have hrt : r₁ = t := by linarith
    have hvalt : f (circ a t) = η := by rw [← hrt]; exact hfr₁
    rcases hpts with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [ht] at hvalt
      linarith [hη.2]
    · rw [ht] at hvalt
      linarith [hη.1]
  · norm_num at hn
    have he1 : r₁ = s := by linarith
    have hvals : f (circ a s) = η := by rw [← he1]; exact hfr₁
    rcases hpts with ⟨hs, _⟩ | ⟨hs, _⟩
    · rw [hs] at hvals
      linarith [hη.1]
    · rw [hs] at hvals
      linarith [hη.2]

theorem p8 : p8_stmt := ⟨p8_1, p8_2⟩

end

end awesome_exams.ma102a.midterm.y2021_spring.p8
