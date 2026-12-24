module

public import awesome_exams.ma212.final.y2020_spring.p1_1.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p1_1

public section

open MeasureTheory Filter

private lemma measurable_phi12 : Measurable (fun u : ℝ => u / (1 - u)) := by
  fun_prop

private noncomputable def nu2 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma nu2_prob : IsProbabilityMeasure nu2 := by
  constructor
  unfold nu2
  rw [Measure.restrict_apply MeasurableSet.univ]
  rw [Set.univ_inter, Real.volume_Ioo]
  norm_num

private noncomputable def mu2 : Measure ℝ := nu2.map (fun u : ℝ => u / (1 - u))

private lemma mu2_prob : IsProbabilityMeasure mu2 := by
  haveI := nu2_prob
  unfold mu2
  infer_instance

private lemma mu2_real_Iic (x : ℝ) : mu2.real (Set.Iic x) = F2 x := by
  unfold mu2 F2
  rw [map_measureReal_apply measurable_phi12 measurableSet_Iic]
  unfold nu2
  rw [measureReal_restrict_apply (measurableSet_Iic.preimage measurable_phi12)]
  by_cases hx : 0 < x
  · have hset : ((fun u : ℝ => u / (1 - u)) ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) (x / (1 + x)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        have hden : 0 < 1 - u := by linarith
        have hx1 : 0 < 1 + x := by linarith
        refine ⟨hu0, ?_⟩
        have h1 : u ≤ x * (1 - u) := (div_le_iff₀ hden).mp hle
        rw [le_div_iff₀ hx1]
        nlinarith
      · rintro ⟨hu0, huq⟩
        have hx1 : 0 < 1 + x := by linarith
        have hq1 : x / (1 + x) < 1 := by
          rw [div_lt_iff₀ hx1]
          linarith
        have hu1 : u < 1 := lt_of_le_of_lt huq hq1
        refine ⟨?_, hu0, hu1⟩
        have hden : 0 < 1 - u := by linarith
        rw [div_le_iff₀ hden]
        have hprod : u * (1 + x) ≤ x := (le_div_iff₀ hx1).mp huq
        nlinarith
    rw [hset]
    rw [Measure.real, Real.volume_Ioc]
    have hqpos : 0 < x / (1 + x) := by
      exact div_pos hx (by linarith)
    rw [sub_zero, ENNReal.toReal_ofReal hqpos.le]
    simp [hx]
  · have hxle : x ≤ 0 := le_of_not_gt hx
    have hset : ((fun u : ℝ => u / (1 - u)) ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      rcases hu with ⟨hle, hu0, hu1⟩
      have hden : 0 < 1 - u := by linarith
      have hpos : 0 < u / (1 - u) := div_pos hu0 hden
      linarith [Set.mem_Iic.mp hle]
    rw [hset]
    simp [hx]

private lemma isDF_F2 : IsDF F2 := by
  refine ⟨mu2, mu2_prob, ?_⟩
  intro x
  exact (mu2_real_Iic x).symm

private lemma not_isDF_F1 : ¬ IsDF F1 := by
  rintro ⟨μ, hprob, hF⟩
  haveI : IsProbabilityMeasure μ := hprob
  have hmono : μ.real (Set.Iic (0 : ℝ)) ≤ μ.real (Set.Iic (1 : ℝ)) :=
    measureReal_mono (μ := μ)
      (by intro x hx; simp only [Set.mem_Iic] at hx ⊢; linarith)
      (measure_ne_top μ _)
  rw [← hF 0, ← hF 1] at hmono
  unfold F1 at hmono
  norm_num at hmono

private lemma not_isDF_F3 : ¬ IsDF F3 := by
  rintro ⟨μ, hprob, hF⟩
  haveI : IsProbabilityMeasure μ := hprob
  have hmono : μ.real (Set.Iic (-1 : ℝ)) ≤ μ.real Set.univ :=
    measureReal_mono (μ := μ) (Set.subset_univ _) (measure_ne_top μ _)
  rw [← hF (-1), probReal_univ] at hmono
  unfold F3 at hmono
  have hgt : (1 : ℝ) < Real.exp (-(-1 : ℝ)) := by
    rw [Real.one_lt_exp_iff]
    norm_num
  linarith

private lemma not_isDF_F4 : ¬ IsDF F4 := by
  rintro ⟨μ, hprob, hF⟩
  haveI : IsProbabilityMeasure μ := hprob
  let t : ℕ → Set ℝ := fun n => Set.Iic (-(n : ℝ))
  have hant : Antitone t := by
    intro m n hmn x hx
    simp only [t, Set.mem_Iic] at hx ⊢
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hinter : (⋂ n, t n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Set.mem_iInter, t, Set.mem_Iic] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    have hxn := hx n
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => μ (t n)) atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ) (s := t)
      (fun n => measurableSet_Iic.nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩
    simpa [hinter, Function.comp_def] using h
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend (ENNReal.ofReal (1 / 4)) (by norm_num)
  have hleENN : μ (t N) ≤ ENNReal.ofReal (1 / 4) := hN N le_rfl
  have hreal_le : μ.real (t N) ≤ 1 / 4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hleENN
    simpa [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using h
  have hF4gt : (1 / 2 : ℝ) < F4 (-(N : ℝ)) := by
    unfold F4
    have hlb : -(Real.pi / 2) < Real.arctan (-(N : ℝ)) := by
      rw [Real.arctan_neg]
      have hlt := Real.arctan_lt_pi_div_two (N : ℝ)
      linarith
    have hdiv : -(Real.pi / 2) / (2 * Real.pi) = -(1 / 4 : ℝ) := by
      field_simp [Real.pi_ne_zero]
      ring
    have hstep : -(Real.pi / 2) / (2 * Real.pi) <
        Real.arctan (-(N : ℝ)) / (2 * Real.pi) := by
      exact div_lt_div_of_pos_right hlb (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith
  have hreal_gt : (1 / 2 : ℝ) < μ.real (t N) := by
    rw [← hF (-(N : ℝ))]
    exact hF4gt
  linarith

theorem p1_1 : p1_1_stmt := by
  refine ⟨isDF_F2, not_isDF_F1, not_isDF_F3, not_isDF_F4⟩

end

end awesome_exams.ma212.final.y2020_spring.p1_1
