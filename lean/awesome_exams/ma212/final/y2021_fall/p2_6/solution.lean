module

public import awesome_exams.ma212.final.y2021_fall.p2_6.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p2_6

open MeasureTheory ProbabilityTheory

public section

private lemma measurable_y26 : Measurable y26 := by
  unfold y26
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma integral_uniformInterval (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(uniformInterval (-1) 2) =
      (1 / 3 : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 2, f x := by
  unfold uniformInterval
  rw [integral_smul_measure]
  have hc : (ENNReal.ofReal ((2 : ℝ) - -1))⁻¹.toReal = (1 : ℝ) / 3 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hc, smul_eq_mul]

private lemma y26_eq_sign_template (x : ℝ) :
    y26 x = if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := by
  unfold y26
  by_cases hpos : 0 < x
  · have hneg : ¬ x < 0 := not_lt.mpr (le_of_lt hpos)
    simp [hpos, hneg]
  · by_cases hneg : x < 0
    · simp [hpos, hneg]
    · simp [hpos, hneg]

private lemma y26_center_eq (x : ℝ) :
    (y26 x - (1 : ℝ) / 3) ^ 2 =
      if x < 0 then (16 : ℝ) / 9 else if 0 < x then (4 : ℝ) / 9 else (1 : ℝ) / 9 := by
  rw [y26_eq_sign_template x]
  by_cases hneg : x < 0
  · have hpos : ¬ 0 < x := not_lt_of_ge (le_of_lt hneg)
    simp [hneg, hpos]
    norm_num
  · by_cases hpos : 0 < x
    · simp [hneg, hpos]
      norm_num
    · simp [hneg, hpos]
      norm_num

private lemma integral_Icc_piecewise_sign (cneg c0 cpos : ℝ)
    (hneg : ∀ x ∈ Set.Ico (-1 : ℝ) 0,
      (if x < 0 then cneg else if 0 < x then cpos else c0) = cneg)
    (h0 : (if (0 : ℝ) < 0 then cneg else if 0 < (0 : ℝ) then cpos else c0) = c0)
    (hpos : ∀ x ∈ Set.Ioc (0 : ℝ) 2,
      (if x < 0 then cneg else if 0 < x then cpos else c0) = cpos) :
    ∫ x in Set.Icc (-1 : ℝ) 2,
      (if x < 0 then cneg else if 0 < x then cpos else c0) ∂(volume : Measure ℝ) =
      cneg + 2 * cpos := by
  let f : ℝ → ℝ := fun x => if x < 0 then cneg else if 0 < x then cpos else c0
  let A : Set ℝ := Set.Ico (-1) 0
  let B : Set ℝ := {0}
  let C : Set ℝ := Set.Ioc (0 : ℝ) 2
  have hIcc : Set.Icc (-1 : ℝ) 2 = A ∪ (B ∪ C) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, A, B, C, Set.mem_Ico, Set.mem_singleton_iff,
      Set.mem_Ioc]
    constructor
    · intro hx
      by_cases hlt : x < 0
      · exact Or.inl ⟨hx.1, hlt⟩
      · by_cases heq : x = 0
        · exact Or.inr (Or.inl heq)
        · have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          exact Or.inr (Or.inr ⟨hpos, hx.2⟩)
    · rintro (h | h | h)
      · exact ⟨h.1, by linarith [h.2]⟩
      · rw [h]; norm_num
      · exact ⟨by linarith [h.1], h.2⟩
  have hA_sub : A ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
  have hBC_sub : B ∪ C ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact ⟨by linarith [hx.1], hx.2⟩
  have hB_sub : B ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    norm_num
  have hC_sub : C ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hm : Measurable f := by
    dsimp [f]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hbound : ∀ x, ‖f x‖ ≤ |cneg| + |c0| + |cpos| := by
    intro x
    rw [Real.norm_eq_abs]
    dsimp [f]
    split_ifs
    all_goals linarith [abs_nonneg cneg, abs_nonneg c0, abs_nonneg cpos]
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 2) (volume : Measure ℝ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (|cneg| + |c0| + |cpos|) ?_
    filter_upwards with x
    exact hbound x
  have hAB_disj : Disjoint A (B ∪ C) := by
    rw [Set.disjoint_left]
    intro x hxA hxBC
    rcases hxBC with hxB | hxC
    · have : x = 0 := hxB
      linarith [hxA.2]
    · linarith [hxA.2, hxC.1]
  have hBC_disj : Disjoint B C := by
    rw [Set.disjoint_left]
    intro x hxB hxC
    have : x = 0 := hxB
    linarith [hxC.1]
  have hmeasBC : MeasurableSet (B ∪ C) :=
    (measurableSet_singleton (0 : ℝ)).union measurableSet_Ioc
  have hIcc_int : ∫ x in Set.Icc (-1 : ℝ) 2, f x ∂(volume : Measure ℝ) =
      ∫ x in A, f x ∂(volume : Measure ℝ) + ∫ x in B ∪ C, f x ∂(volume : Measure ℝ) := by
    rw [hIcc]
    exact setIntegral_union (μ := (volume : Measure ℝ)) hAB_disj hmeasBC
      (hf_int.mono_set hA_sub) (hf_int.mono_set hBC_sub)
  have hBC_int : ∫ x in B ∪ C, f x ∂(volume : Measure ℝ) =
      ∫ x in B, f x ∂(volume : Measure ℝ) + ∫ x in C, f x ∂(volume : Measure ℝ) := by
    exact setIntegral_union (μ := (volume : Measure ℝ)) hBC_disj measurableSet_Ioc
      (hf_int.mono_set hB_sub) (hf_int.mono_set hC_sub)
  have hA_val : ∫ x in A, f x ∂(volume : Measure ℝ) = cneg := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x hx => hneg x hx)]
    rw [setIntegral_const]
    have hvol : (volume : Measure ℝ).real A = 1 := by
      simp [A, Measure.real, Real.volume_Ico]
    rw [hvol]
    simp
  have hB_val : ∫ x in B, f x ∂(volume : Measure ℝ) = 0 := by
    have hEq : ∀ x ∈ B, f x = c0 := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa [f] using h0
    rw [setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) (fun x hx => hEq x hx)]
    rw [setIntegral_const]
    have hvol : (volume : Measure ℝ).real B = 0 := by
      simp [B, Measure.real, Real.volume_singleton]
    rw [hvol]
    simp
  have hC_val : ∫ x in C, f x ∂(volume : Measure ℝ) = 2 * cpos := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => hpos x hx)]
    rw [setIntegral_const]
    have hvol : (volume : Measure ℝ).real C = 2 := by
      simp [C, Measure.real, Real.volume_Ioc]
    rw [hvol]
    simp [mul_comm]
  rw [hIcc_int, hBC_int, hA_val, hB_val, hC_val]
  ring

theorem p2_6 : p2_6_stmt := by
  have hmean_int : ∫ x : ℝ, y26 x ∂(uniformInterval (-1) 2) = (1 : ℝ) / 3 := by
    rw [integral_uniformInterval]
    have hIcc : ∫ x in Set.Icc (-1 : ℝ) 2, y26 x = 1 := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => y26_eq_sign_template x)]
      have h := integral_Icc_piecewise_sign (cneg := -1) (c0 := 0) (cpos := 1)
        (by intro x hx; simp [hx.2])
        (by norm_num)
        (by intro x hx; have hnot : ¬ x < 0 := not_lt_of_ge (le_of_lt hx.1); simp [hnot, hx.1])
      norm_num at h
      exact h
    rw [hIcc]
    norm_num
  change variance y26 (uniformInterval (-1) 2) = (8 : ℝ) / 9
  rw [variance_eq_integral measurable_y26.aemeasurable, hmean_int]
  have hcenter : ∫ x : ℝ, (y26 x - (1 : ℝ) / 3) ^ 2 ∂(uniformInterval (-1) 2) =
      (8 : ℝ) / 9 := by
    rw [integral_uniformInterval]
    have hIcc : ∫ x in Set.Icc (-1 : ℝ) 2, (y26 x - (1 : ℝ) / 3) ^ 2 = (8 : ℝ) / 3 := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => y26_center_eq x)]
      have h := integral_Icc_piecewise_sign (cneg := (16 : ℝ) / 9) (c0 := (1 : ℝ) / 9)
        (cpos := (4 : ℝ) / 9)
        (by intro x hx; simp [hx.2])
        (by norm_num)
        (by intro x hx; have hnot : ¬ x < 0 := not_lt_of_ge (le_of_lt hx.1); simp [hnot, hx.1])
      norm_num at h ⊢
      simpa using h
    rw [hIcc]
    norm_num
  exact hcenter

end

end awesome_exams.ma212.final.y2021_fall.p2_6
