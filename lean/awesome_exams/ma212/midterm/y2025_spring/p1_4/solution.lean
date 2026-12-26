module

public import awesome_exams.ma212.midterm.y2025_spring.p1_4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_4

open MeasureTheory

@[expose] public section

private lemma density14_eq_indicator :
    density14 = (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ => 1 - |x|) := by
  funext x
  unfold density14
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · have hle : |x| ≤ 1 := abs_le.mpr hx
    rw [ite_eq_left hle, Set.indicator_of_mem hx]
  · have hnot : ¬ |x| ≤ 1 := by
      intro hle
      exact hx (abs_le.mp hle)
    rw [ite_eq_right hnot, Set.indicator_of_notMem hx]

private lemma density14_nonneg (x : ℝ) : 0 ≤ density14 x := by
  unfold density14
  split_ifs with h
  · have hle : |x| ≤ 1 := h
    linarith [abs_nonneg x]
  · rfl

private lemma density14_eq_indicator_ofReal :
    (fun x : ℝ => ENNReal.ofReal (density14 x)) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x : ℝ => ENNReal.ofReal (1 - |x|)) := by
  funext x
  rw [density14_eq_indicator]
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rw [ENNReal.ofReal_zero]

private lemma integral_one_sub_abs_Icc {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Icc (-1 : ℝ) b, (1 - |x|) = 1 / 2 + b - b ^ 2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc]
  have hsplit : Set.Ioc (-1 : ℝ) b = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) b :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) hb).symm
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hint1 : IntegrableOn (fun x : ℝ => 1 - |x|) (Set.Ioc (-1 : ℝ) 0) volume := by
    have hcont : ContinuousOn (fun x : ℝ => 1 - |x|) (Set.Icc (-1 : ℝ) 0) :=
      (continuous_const.sub continuous_abs).continuousOn
    exact (ContinuousOn.integrableOn_compact isCompact_Icc hcont).mono_set
      Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun x : ℝ => 1 - |x|) (Set.Ioc (0 : ℝ) b) volume := by
    have hcont : ContinuousOn (fun x : ℝ => 1 - |x|) (Set.Icc (0 : ℝ) b) :=
      (continuous_const.sub continuous_abs).continuousOn
    exact (ContinuousOn.integrableOn_compact isCompact_Icc hcont).mono_set
      Set.Ioc_subset_Icc_self
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have h1 : ∫ x in Set.Ioc (-1 : ℝ) 0, (1 - |x|) = ∫ x in Set.Ioc (-1 : ℝ) 0, (1 + x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change 1 - |x| = 1 + x
    rw [abs_of_nonpos hx.2]
    ring
  have h2 : ∫ x in Set.Ioc (0 : ℝ) b, (1 - |x|) = ∫ x in Set.Ioc (0 : ℝ) b, (1 - x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change 1 - |x| = 1 - x
    rw [abs_of_pos hx.1]
  rw [h1, h2, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
    ← intervalIntegral.integral_of_le hb]
  have hI1 := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 0)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  have hI2 := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := b)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  have e1 : ∫ x in (-1 : ℝ)..0, (1 + x) =
      (∫ x in (-1 : ℝ)..0, (1 : ℝ)) + ∫ x in (-1 : ℝ)..0, x := by
    simpa using hI1
  have e2 : ∫ x in (0 : ℝ)..b, (1 - x) =
      (∫ x in (0 : ℝ)..b, (1 : ℝ)) - ∫ x in (0 : ℝ)..b, x := by
    simpa using hI2
  rw [e1, e2, intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_const, integral_id]
  simp
  ring

private lemma measure14_real_apply {S : Set ℝ} (hS : MeasurableSet S) :
    measure14.real S = ∫ x in (S ∩ Set.Icc (-1 : ℝ) 1), (1 - |x|) := by
  unfold measure14
  rw [withDensity_real_apply _ hS, density14_eq_indicator_ofReal,
    setLIntegral_indicator measurableSet_Icc]
  have hcomm : Set.Icc (-1 : ℝ) 1 ∩ S = S ∩ Set.Icc (-1 : ℝ) 1 := Set.inter_comm _ _
  rw [hcomm]
  have hT : MeasurableSet (S ∩ Set.Icc (-1 : ℝ) 1) := hS.inter measurableSet_Icc
  have hcont : ContinuousOn (fun x : ℝ => 1 - |x|) (Set.Icc (-1 : ℝ) 1) :=
    (continuous_const.sub continuous_abs).continuousOn
  have hintIcc : IntegrableOn (fun x : ℝ => 1 - |x|) (Set.Icc (-1 : ℝ) 1) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc hcont
  have hintT : IntegrableOn (fun x : ℝ => 1 - |x|) (S ∩ Set.Icc (-1 : ℝ) 1) volume :=
    hintIcc.mono_set Set.inter_subset_right
  have hnn : 0 ≤ᵐ[volume.restrict (S ∩ Set.Icc (-1 : ℝ) 1)] (fun x : ℝ => 1 - |x|) := by
    filter_upwards [ae_restrict_mem hT] with x hx
    have hxabs : |x| ≤ 1 := abs_le.mpr hx.2
    exact sub_nonneg.mpr hxabs
  have hlin := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (S ∩ Set.Icc (-1 : ℝ) 1)) hintT hnn
  rw [← hlin]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)

theorem p1_4 : p1_4_stmt := by
  have hprob : IsProbabilityMeasure measure14 := by
    rw [isProbabilityMeasure_iff_real]
    rw [measure14_real_apply MeasurableSet.univ]
    have hset : Set.univ ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp
    rw [hset, integral_one_sub_abs_Icc (b := (1 : ℝ)) (by norm_num)]
    norm_num
  refine ⟨hprob, ?_⟩
  rw [measure14_real_apply measurableSet_Iic]
  have hset : Set.Iic ((1 : ℝ) / 2) ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Icc (-1 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [hset, integral_one_sub_abs_Icc (b := (1 / 2 : ℝ)) (by norm_num)]
  norm_num

end

end awesome_exams.ma212.midterm.y2025_spring.p1_4
