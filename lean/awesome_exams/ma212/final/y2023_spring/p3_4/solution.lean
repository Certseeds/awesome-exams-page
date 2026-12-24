module

public import awesome_exams.ma212.final.y2023_spring.p3_4.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2023_spring.p3_4

open MeasureTheory ProbabilityTheory

public section

private lemma pdf34_nonneg (a : ℝ) (_ha : 0 < a) (x : ℝ) : 0 ≤ pdf34 a x := by
  unfold pdf34
  by_cases h : 0 ≤ x ∧ x ≤ a
  · rw [ite_eq_left h]
    exact div_nonneg (by linarith [h.1]) (sq_nonneg a)
  · rw [ite_eq_right h]

private lemma mean34_eq (a : ℝ) (ha : 0 < a) : mean34 a = 2 * a / 3 := by
  unfold mean34 popMeasure34
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (pdf34 a x)).toReal = pdf34 a x :=
      fun x => ENNReal.toReal_ofReal (pdf34_nonneg a ha x)
    simp_rw [htoReal, smul_eq_mul]
    have hfun : (fun x : ℝ => pdf34 a x * x) =
        (Set.Icc (0 : ℝ) a).indicator (fun x : ℝ => (2 / a ^ 2) * x ^ 2) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) a
      · rw [Set.indicator_of_mem hx]
        have hx' : 0 ≤ x ∧ x ≤ a := hx
        simp [pdf34, hx'.1, hx'.2]
        field_simp [ha.ne']
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ (0 ≤ x ∧ x ≤ a) := hx
        simp [pdf34, hx']
    rw [hfun, integral_indicator measurableSet_Icc]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le ha.le]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp [ha.ne']
    ring
  · have hm : Measurable (fun x : ℝ => pdf34 a x) := by
      have hpdf_eq : (fun x : ℝ => pdf34 a x) =
          (Set.Icc (0 : ℝ) a).indicator (fun x : ℝ => 2 * x / a ^ 2) := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) a
        · rw [Set.indicator_of_mem hx]
          have hx' : 0 ≤ x ∧ x ≤ a := hx
          simp [pdf34, hx'.1, hx'.2]
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬ (0 ≤ x ∧ x ≤ a) := hx
          simp [pdf34, hx']
      rw [hpdf_eq]
      exact (by fun_prop : Measurable fun x : ℝ => 2 * x / a ^ 2).indicator measurableSet_Icc
    exact Measurable.ennreal_ofReal hm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma sampleMax_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) :
    x i ≤ sampleMax34 x := by
  unfold sampleMax34
  exact Finset.le_max' _ (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma exists_eq_sampleMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∃ i : ι, x i = sampleMax34 x := by
  have hmem : sampleMax34 x ∈ Finset.univ.image x := by
    unfold sampleMax34
    exact Finset.max'_mem _ _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

private lemma sampleMax_pos {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i : ι, 0 < x i) : 0 < sampleMax34 x := by
  obtain ⟨i, hi⟩ := exists_eq_sampleMax x
  rw [← hi]
  exact hx i

private lemma sampleMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i : ι, 0 < x i) : 0 < sampleMean34 x := by
  unfold sampleMean34
  have hsum : 0 < ∑ i : ι, x i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hcard) hsum

private lemma likelihood34_eq_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 < x i) {a : ℝ}
    (ha : 0 < a) (hMa : sampleMax34 x ≤ a) :
    likelihood34 x a =
      (∏ i : ι, 2 * x i) * ((a ^ 2)⁻¹) ^ Fintype.card ι := by
  unfold likelihood34
  rw [ite_eq_left ha]
  have hf : ∀ i : ι, pdf34 a (x i) = (2 * x i) * (a ^ 2)⁻¹ := by
    intro i
    have h0 : 0 ≤ x i := le_of_lt (hx i)
    have hxa : x i ≤ a := le_trans (sampleMax_le x i) hMa
    unfold pdf34
    rw [ite_eq_left ⟨h0, hxa⟩, div_eq_mul_inv]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const]

private lemma likelihood34_eq_zero_of_lt_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (_hx : ∀ i : ι, 0 < x i) {a : ℝ}
    (ha : 0 < a) (haM : a < sampleMax34 x) :
    likelihood34 x a = 0 := by
  unfold likelihood34
  rw [ite_eq_left ha]
  obtain ⟨i, hi⟩ := exists_eq_sampleMax x
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  unfold pdf34
  have hnot : ¬ (0 ≤ x i ∧ x i ≤ a) := by
    rintro ⟨_, hle⟩
    rw [hi] at hle
    linarith
  rw [ite_eq_right hnot]

private lemma likelihood34_pos_at_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 < x i) :
    0 < likelihood34 x (sampleMax34 x) := by
  unfold likelihood34
  rw [ite_eq_left (sampleMax_pos x hx)]
  exact Finset.prod_pos fun i _ => by
    have h0 := hx i
    have hle := sampleMax_le x i
    have hMpos := sampleMax_pos x hx
    unfold pdf34
    rw [ite_eq_left ⟨le_of_lt h0, hle⟩]
    exact div_pos (by linarith) (pow_pos hMpos 2)

private lemma likelihood34_lt_at_max_of_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 < x i) {a : ℝ}
    (ha : 0 < a) (haM : sampleMax34 x < a) :
    likelihood34 x a < likelihood34 x (sampleMax34 x) := by
  have hMpos := sampleMax_pos x hx
  rw [likelihood34_eq_prod x hx ha (le_of_lt haM),
    likelihood34_eq_prod x hx hMpos le_rfl]
  have hC : 0 < ∏ i : ι, 2 * x i :=
    Finset.prod_pos fun i _ => by linarith [hx i]
  have hinv : (a ^ 2)⁻¹ < (sampleMax34 x ^ 2)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    exact pow_lt_pow_left₀ haM (le_of_lt hMpos) (by norm_num)
  have hpow : ((a ^ 2)⁻¹) ^ Fintype.card ι <
      ((sampleMax34 x ^ 2)⁻¹) ^ Fintype.card ι :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr (by positivity)) Fintype.card_ne_zero
  exact mul_lt_mul_of_pos_left hpow hC

private lemma likelihood34_le_at_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 < x i) {a : ℝ} (ha : 0 < a) :
    likelihood34 x a ≤ likelihood34 x (sampleMax34 x) := by
  by_cases hle : sampleMax34 x ≤ a
  · by_cases heq : a = sampleMax34 x
    · rw [heq]
    · have hlt : sampleMax34 x < a := lt_of_le_of_ne hle (Ne.symm heq)
      exact le_of_lt (likelihood34_lt_at_max_of_gt x hx ha hlt)
  · have hlt : a < sampleMax34 x := lt_of_not_ge hle
    rw [likelihood34_eq_zero_of_lt_max x hx ha hlt]
    exact le_of_lt (likelihood34_pos_at_max x hx)

theorem p3_4_1 : p3_4_1_stmt := by
  intro ι _ _ x hx
  have hmeanpos := sampleMean_pos x hx
  constructor
  · intro a
    constructor
    · intro ha
      obtain ⟨ha0, hme⟩ := ha
      rw [mean34_eq a ha0] at hme
      rw [← hme]
      ring
    · intro hEq
      refine ⟨?_, ?_⟩
      · rw [hEq]
        positivity
      · rw [mean34_eq _ (by rw [hEq]; positivity), hEq]
        ring
  · intro a
    constructor
    · intro hM
      obtain ⟨ha, hle⟩ := hM
      have hMpos := sampleMax_pos x hx
      have hleM : likelihood34 x (sampleMax34 x) ≤ likelihood34 x a := hle _ hMpos
      have hposM := likelihood34_pos_at_max x hx
      have hMle : sampleMax34 x ≤ a := by
        by_contra h
        have hlt : a < sampleMax34 x := lt_of_not_ge h
        have h0 := likelihood34_eq_zero_of_lt_max x hx ha hlt
        linarith
      have hnot : ¬ sampleMax34 x < a := by
        intro hlt
        have hstrict := likelihood34_lt_at_max_of_gt x hx ha hlt
        linarith
      exact (le_antisymm hMle (le_of_not_gt hnot)).symm
    · intro hEq
      subst a
      exact ⟨sampleMax_pos x hx, fun b hb => likelihood34_le_at_max x hx hb⟩

private lemma pdf34_measurable (α : ℝ) : Measurable (pdf34 α) := by
  have hpdf_eq : (fun x : ℝ => pdf34 α x) =
      (Set.Icc (0 : ℝ) α).indicator (fun x : ℝ => 2 * x / α ^ 2) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) α
    · rw [Set.indicator_of_mem hx]
      have hx' : 0 ≤ x ∧ x ≤ α := hx
      simp [pdf34, hx'.1, hx'.2]
    · rw [Set.indicator_of_notMem hx]
      have hx' : ¬ (0 ≤ x ∧ x ≤ α) := hx
      simp [pdf34, hx']
  change Measurable (fun x : ℝ => pdf34 α x)
  rw [hpdf_eq]
  exact (by fun_prop : Measurable fun x : ℝ => 2 * x / α ^ 2).indicator measurableSet_Icc

private lemma pdf34_indicator (α x : ℝ) :
    pdf34 α x = (Set.Icc (0 : ℝ) α).indicator (fun x : ℝ => 2 * x / α ^ 2) x := by
  unfold pdf34
  by_cases hx : x ∈ Set.Icc (0 : ℝ) α
  · rw [Set.indicator_of_mem hx]
    have hx' : 0 ≤ x ∧ x ≤ α := hx
    rw [ite_eq_left hx']
  · rw [Set.indicator_of_notMem hx]
    have hx' : ¬ (0 ≤ x ∧ x ≤ α) := hx
    rw [ite_eq_right hx']

private lemma integral_pdf34_Iic (α : ℝ) (hα : 0 < α) (t : ℝ) :
    ∫ x in Set.Iic t, pdf34 α x =
      if t < 0 then 0 else if t ≤ α then (t / α) ^ 2 else 1 := by
  rw [setIntegral_congr_fun measurableSet_Iic (fun x _ => pdf34_indicator α x)]
  rw [setIntegral_indicator measurableSet_Icc]
  by_cases ht0 : t < 0
  · rw [ite_eq_left ht0]
    have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx _
      linarith
    rw [hset]
    simp
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    rw [ite_eq_right ht0]
    by_cases htα : t ≤ α
    · rw [ite_eq_left htα]
      have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = Set.Icc (0 : ℝ) t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hxt, h0, _⟩
          exact ⟨h0, hxt⟩
        · rintro ⟨h0, hxt⟩
          exact ⟨hxt, h0, le_trans hxt htα⟩
      rw [hset]
      have hfun : (fun x : ℝ => 2 * x / α ^ 2) = fun x : ℝ => (2 / α ^ 2) * x := by
        ext x; ring
      rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht0']
      rw [intervalIntegral.integral_const_mul]
      have hpow : ∫ x in (0 : ℝ)..t, x = t ^ 2 / 2 := by
        simp
      rw [hpow]
      field_simp [hα.ne']
    · have hαt : α < t := lt_of_not_ge htα
      rw [ite_eq_right htα]
      have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = Set.Icc (0 : ℝ) α := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨_, h0, hα'⟩
          exact ⟨h0, hα'⟩
        · rintro ⟨h0, hα'⟩
          exact ⟨le_trans hα' (le_of_lt hαt), h0, hα'⟩
      rw [hset]
      have hfun : (fun x : ℝ => 2 * x / α ^ 2) = fun x : ℝ => (2 / α ^ 2) * x := by
        ext x; ring
      rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (le_of_lt hα)]
      rw [intervalIntegral.integral_const_mul]
      have hpow : ∫ x in (0 : ℝ)..α, x = α ^ 2 / 2 := by
        simp
      rw [hpow]
      field_simp [hα.ne']

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : AEStronglyMeasurable f volume) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.restrict)).symm

private lemma popMeasure34_real_Iic (α : ℝ) (hα : 0 < α) (t : ℝ) :
    (popMeasure34 α).real (Set.Iic t) =
      if t < 0 then 0 else if t ≤ α then (t / α) ^ 2 else 1 := by
  have h : popMeasure34 α = volume.withDensity (fun x => ENNReal.ofReal (pdf34 α x)) := rfl
  rw [h, real_withDensity (pdf34 α) (pdf34_nonneg α hα)
    (pdf34_measurable α).aestronglyMeasurable measurableSet_Iic]
  exact integral_pdf34_Iic α hα t

private noncomputable def maxDensity34 (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ α then (2 * (n : ℝ)) * t ^ (2 * n - 1) / α ^ (2 * n) else 0

private lemma maxDensity34_nonneg (α : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ maxDensity34 α n t := by
  unfold maxDensity34
  by_cases h : 0 ≤ t ∧ t ≤ α
  · rw [ite_eq_left h]
    have ht : 0 ≤ t := h.1
    have hα0 : 0 ≤ α := le_trans ht h.2
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg ht _)) (pow_nonneg hα0 _)
  · rw [ite_eq_right h]

private lemma maxDensity34_indicator (α : ℝ) (n : ℕ) (t : ℝ) :
    maxDensity34 α n t =
      (Set.Icc (0 : ℝ) α).indicator
        (fun t : ℝ => (2 * (n : ℝ) / α ^ (2 * n)) * t ^ (2 * n - 1)) t := by
  unfold maxDensity34
  by_cases ht : t ∈ Set.Icc (0 : ℝ) α
  · rw [Set.indicator_of_mem ht]
    have ht' : 0 ≤ t ∧ t ≤ α := ht
    rw [ite_eq_left ht']
    ring
  · rw [Set.indicator_of_notMem ht]
    have ht' : ¬ (0 ≤ t ∧ t ≤ α) := ht
    rw [ite_eq_right ht']

private lemma maxDensity34_measurable (α : ℝ) (n : ℕ) : Measurable (maxDensity34 α n) := by
  have heq : maxDensity34 α n =
      (Set.Icc (0 : ℝ) α).indicator
        (fun t : ℝ => (2 * (n : ℝ) / α ^ (2 * n)) * t ^ (2 * n - 1)) := by
    ext t
    exact maxDensity34_indicator α n t
  rw [heq]
  exact (by fun_prop : Measurable fun t : ℝ =>
    (2 * (n : ℝ) / α ^ (2 * n)) * t ^ (2 * n - 1)).indicator measurableSet_Icc

private lemma integral_maxDensity34_Iic (α : ℝ) (n : ℕ) (hα : 0 < α) (hn : 0 < n) (t : ℝ) :
    ∫ x in Set.Iic t, maxDensity34 α n x =
      if t < 0 then 0 else if t ≤ α then (t / α) ^ (2 * n) else 1 := by
  rw [setIntegral_congr_fun measurableSet_Iic (fun x _ => maxDensity34_indicator α n x)]
  rw [setIntegral_indicator measurableSet_Icc]
  have h2n : (2 * (n : ℝ)) ≠ 0 := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
    positivity
  by_cases ht0 : t < 0
  · rw [ite_eq_left ht0]
    have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx _
      linarith
    rw [hset]
    simp
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    rw [ite_eq_right ht0]
    by_cases htα : t ≤ α
    · rw [ite_eq_left htα]
      have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = Set.Icc (0 : ℝ) t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hxt, h0, _⟩
          exact ⟨h0, hxt⟩
        · rintro ⟨h0, hxt⟩
          exact ⟨hxt, h0, le_trans hxt htα⟩
      rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht0']
      rw [intervalIntegral.integral_const_mul]
      have hpow : ∫ x in (0 : ℝ)..t, x ^ (2 * n - 1) = t ^ (2 * n) / (2 * (n : ℝ)) := by
        rw [integral_pow]
        have hnat : 2 * n - 1 + 1 = 2 * n := by omega
        have hden : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hnat
        have h2npos : 2 * n ≠ 0 := by omega
        rw [hnat, hden]
        simp [h2npos]
      rw [hpow]
      rw [div_pow]
      field_simp [hα.ne', h2n]
    · have hαt : α < t := lt_of_not_ge htα
      rw [ite_eq_right htα]
      have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) α = Set.Icc (0 : ℝ) α := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨_, h0, hα'⟩
          exact ⟨h0, hα'⟩
        · rintro ⟨h0, hα'⟩
          exact ⟨le_trans hα' (le_of_lt hαt), h0, hα'⟩
      rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (le_of_lt hα)]
      rw [intervalIntegral.integral_const_mul]
      have hpow : ∫ x in (0 : ℝ)..α, x ^ (2 * n - 1) = α ^ (2 * n) / (2 * (n : ℝ)) := by
        rw [integral_pow]
        have hnat : 2 * n - 1 + 1 = 2 * n := by omega
        have hden : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hnat
        have h2npos : 2 * n ≠ 0 := by omega
        rw [hnat, hden]
        simp [h2npos]
      rw [hpow]
      field_simp [hα.ne', h2n]

private lemma denseasure34_real_Iic (α : ℝ) (n : ℕ) (hα : 0 < α) (hn : 0 < n) (t : ℝ) :
    (volume.withDensity (fun x => ENNReal.ofReal (maxDensity34 α n x))).real (Set.Iic t) =
      if t < 0 then 0 else if t ≤ α then (t / α) ^ (2 * n) else 1 := by
  rw [real_withDensity (maxDensity34 α n) (maxDensity34_nonneg α n)
    (maxDensity34_measurable α n).aestronglyMeasurable measurableSet_Iic]
  exact integral_maxDensity34_Iic α n hα hn t

private lemma denseasure34_prob (α : ℝ) (n : ℕ) (hα : 0 < α) (hn : 0 < n) :
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (maxDensity34 α n x))) := by
  rw [isProbabilityMeasure_iff_real]
  rw [real_withDensity (maxDensity34 α n) (maxDensity34_nonneg α n)
    (maxDensity34_measurable α n).aestronglyMeasurable MeasurableSet.univ]
  rw [setIntegral_univ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic α) ?_]
  · rw [integral_maxDensity34_Iic α n hα hn α]
    rw [ite_eq_right (not_lt.mpr hα.le), ite_eq_left le_rfl]
    simp [hα.ne']
  · intro x hx
    have hαx : α < x := by
      rw [Set.mem_Iic] at hx
      exact lt_of_not_ge hx
    unfold maxDensity34
    rw [ite_eq_right]
    rintro ⟨_, hle⟩
    linarith

private lemma sampleMax_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (t : ℝ) :
    sampleMax34 x ≤ t ↔ ∀ i : ι, x i ≤ t := by
  constructor
  · intro h i
    exact le_trans (sampleMax_le x i) h
  · intro h
    unfold sampleMax34
    refine Finset.max'_le _ _ t ?_
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact h i

private lemma sampleMax_eq_iSup {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    sampleMax34 x = ⨆ i, x i := by
  have hbdd : BddAbove (Set.range x) := (Set.finite_range x).bddAbove
  refine le_antisymm ?_ ?_
  · unfold sampleMax34
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact le_ciSup hbdd i
  · exact ciSup_le (fun i => sampleMax_le x i)

private lemma hasLaw_sampleMax34 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (α : ℝ) (hα : 0 < α)
    (X : Fin n → Ω → ℝ)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (popMeasure34 α) P)
    (hindep : iIndepFun X P) :
    HasLaw (fun ω : Ω => sampleMax34 (fun i : Fin n => X i ω))
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))) P := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let D : Measure ℝ := volume.withDensity (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))
  haveI : IsProbabilityMeasure D := denseasure34_prob α n hα hn
  have hmeas : AEMeasurable (fun ω : Ω => sampleMax34 (fun i : Fin n => X i ω)) P := by
    have hEq : (fun ω : Ω => sampleMax34 (fun i : Fin n => X i ω)) =
        fun ω : Ω => ⨆ i : Fin n, X i ω := by
      ext ω
      exact sampleMax_eq_iSup (fun i : Fin n => X i ω)
    rw [hEq]
    exact AEMeasurable.iSup (fun i => (hlaw i).aemeasurable)
  refine ⟨hmeas, ?_⟩
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real, cdf_eq_real]
  rw [map_measureReal_apply_of_aemeasurable hmeas measurableSet_Iic]
  change P.real {ω : Ω | sampleMax34 (fun i : Fin n => X i ω) ≤ t} =
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))).real (Set.Iic t)
  have hset : {ω : Ω | sampleMax34 (fun i : Fin n => X i ω) ≤ t} =
      ⋂ i ∈ Finset.univ, (X i) ⁻¹' Set.Iic t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
      Finset.mem_univ, true_implies]
    exact sampleMax_le_iff (fun i : Fin n => X i ω) t
  have hprod := hindep.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin n))
    (sets := fun _ : Fin n => Set.Iic t) (fun _ _ => measurableSet_Iic)
  have hterm : ∀ i : Fin n, (P ((X i) ⁻¹' Set.Iic t)).toReal =
      (popMeasure34 α).real (Set.Iic t) := by
    intro i
    calc (P ((X i) ⁻¹' Set.Iic t)).toReal
        = P.real ((X i) ⁻¹' Set.Iic t) := rfl
      _ = (popMeasure34 α).real (Set.Iic t) :=
          (hlaw i).measureReal_eq measurableSet_Iic
  have hprob_real : P.real {ω : Ω | sampleMax34 (fun i : Fin n => X i ω) ≤ t} =
      ((popMeasure34 α).real (Set.Iic t)) ^ n := by
    calc P.real {ω : Ω | sampleMax34 (fun i : Fin n => X i ω) ≤ t}
        = (P (⋂ i ∈ Finset.univ, (X i) ⁻¹' Set.Iic t)).toReal := by
          rw [hset, measureReal_def]
      _ = (∏ i ∈ Finset.univ, P ((X i) ⁻¹' Set.Iic t)).toReal := by rw [hprod]
      _ = ∏ i ∈ Finset.univ, (P ((X i) ⁻¹' Set.Iic t)).toReal :=
          ENNReal.toReal_prod _ _
      _ = ∏ i ∈ Finset.univ, (popMeasure34 α).real (Set.Iic t) :=
          Finset.prod_congr rfl (fun i _ => hterm i)
      _ = ((popMeasure34 α).real (Set.Iic t)) ^ n := by
          rw [Finset.prod_const]
          simp
  have hpop_pow : ((popMeasure34 α).real (Set.Iic t)) ^ n =
      if t < 0 then 0 else if t ≤ α then (t / α) ^ (2 * n) else 1 := by
    rw [popMeasure34_real_Iic α hα t]
    split_ifs with ht0 htα
    · rw [zero_pow (NeZero.ne n)]
    · rw [← pow_mul]
    · rw [one_pow]
  rw [hprob_real, hpop_pow]
  exact (denseasure34_real_Iic α n hα hn t).symm

private lemma integral_id_denseasure (α : ℝ) (n : ℕ) (hα : 0 < α) (hn : 0 < n) :
    ∫ x : ℝ, x ∂(volume.withDensity
        (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))) =
      2 * (n : ℝ) * α / (2 * (n : ℝ) + 1) := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ,
        (ENNReal.ofReal (maxDensity34 α n x)).toReal = maxDensity34 α n x :=
      fun x => ENNReal.toReal_ofReal (maxDensity34_nonneg α n x)
    simp_rw [htoReal, smul_eq_mul]
    have hfun : (fun x : ℝ => maxDensity34 α n x * x) =
        (Set.Icc (0 : ℝ) α).indicator
          (fun x : ℝ => (2 * (n : ℝ) / α ^ (2 * n)) * x ^ (2 * n)) := by
      ext x
      rw [maxDensity34_indicator α n x]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) α
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hpowx : x ^ (2 * n - 1) * x = x ^ (2 * n) := by
          rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
        rw [mul_assoc, hpowx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        simp
    rw [hfun, integral_indicator measurableSet_Icc]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hα.le]
    rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ x in (0 : ℝ)..α, x ^ (2 * n) = α ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
      rw [integral_pow]
      have hnat : 2 * n + 1 = 2 * n + 1 := rfl
      have hden : ((2 * n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [hden]
      simp
    rw [hpow]
    have h2n : (2 * (n : ℝ)) ≠ 0 := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
      positivity
    have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hα.ne', h2n, hden]
    ring
  · have hm : Measurable (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x)) :=
      Measurable.ennreal_ofReal (maxDensity34_measurable α n)
    exact hm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

theorem p3_4_2 : p3_4_2_stmt := by
  intro n _ α k hα Ω _ P _ X hlaw hindep
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hM_law := hasLaw_sampleMax34 P α hα X hlaw hindep
  have hlhs : (∫ ω : Ω, k * sampleMax34 (fun i : Fin n => X i ω) ∂P) =
      k * (2 * (n : ℝ) * α / (2 * (n : ℝ) + 1)) := by
    calc (∫ ω : Ω, k * sampleMax34 (fun i : Fin n => X i ω) ∂P)
        = ∫ x : ℝ, k * x ∂(volume.withDensity
            (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))) := by
          simpa [Function.comp_def] using
            hM_law.integral_comp (f := fun x : ℝ => k * x) (by fun_prop)
      _ = k * ∫ x : ℝ, x ∂(volume.withDensity
            (fun x : ℝ => ENNReal.ofReal (maxDensity34 α n x))) := by
          rw [integral_const_mul]
      _ = k * (2 * (n : ℝ) * α / (2 * (n : ℝ) + 1)) := by
          rw [integral_id_denseasure α n hα hn]
  rw [hlhs]
  have h2n : 2 * (n : ℝ) ≠ 0 := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
    positivity
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · intro h
    have h := h
    field_simp [hα.ne', h2n, hden] at h
    field_simp [h2n]
    linarith
  · intro hk
    rw [hk]
    field_simp [hα.ne', h2n, hden]

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.final.y2023_spring.p3_4
