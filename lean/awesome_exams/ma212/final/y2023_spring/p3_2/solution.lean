module

public import awesome_exams.ma212.final.y2023_spring.p3_2.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedTactic false

open MeasureTheory ProbabilityTheory

namespace awesome_exams.ma212.final.y2023_spring.p3_2

public section

private lemma jointWeight32_nonneg (ω : Bool × Fin 3) : 0 ≤ jointWeight32 ω := by
  rcases ω with ⟨b, j⟩
  fin_cases j <;> cases b <;> norm_num [jointWeight32, table32]

private lemma jointMeasure32_apply (s : Set (Bool × Fin 3)) :
    jointMeasure32 s = ENNReal.ofReal (∑ ω, s.indicator jointWeight32 ω) := by
  unfold jointMeasure32
  rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  trans ∑ ω : Bool × Fin 3, ENNReal.ofReal (s.indicator jointWeight32 ω)
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases h : ω ∈ s
    · simp [h, Set.indicator]
    · simp [h, Set.indicator]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
      by_cases h : ω ∈ s <;> simp [Set.indicator, h, jointWeight32_nonneg])]

private lemma jointMeasure32_real_apply (s : Set (Bool × Fin 3)) :
    jointMeasure32.real s = ∑ ω, s.indicator jointWeight32 ω := by
  rw [measureReal_def, jointMeasure32_apply]
  rw [ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun ω _ => by
    by_cases h : ω ∈ s <;> simp [Set.indicator, h, jointWeight32_nonneg]

private lemma jointMeasure32_real_singleton (ω : Bool × Fin 3) :
    jointMeasure32.real {ω} = jointWeight32 ω := by
  rw [jointMeasure32_real_apply]
  rw [Finset.sum_eq_single ω]
  · simp
  · intro b _ hb
    simp [Set.indicator, hb]
  · intro h
    exact absurd (Finset.mem_univ ω) h

private lemma sum_all_weights :
    (∑ ω : Bool × Fin 3, jointWeight32 ω) = 1 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, jointWeight32, table32]
  norm_num

private lemma eval_sum_set (s : Set (Bool × Fin 3)) (v : ℝ)
    (h : ∑ ω, s.indicator jointWeight32 ω = v) :
    jointMeasure32.real s = v := by
  rw [jointMeasure32_real_apply, h]

private lemma margX0 : jointMeasure32.real {ω : Bool × Fin 3 | xVal32 ω = (0 : ℝ)} = 2 / 5 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    xVal32, jointWeight32, table32]
  norm_num

private lemma margX1 : jointMeasure32.real {ω : Bool × Fin 3 | xVal32 ω = (1 : ℝ)} = 3 / 5 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    xVal32, jointWeight32, table32]
  norm_num

private lemma margY0 : jointMeasure32.real {ω : Bool × Fin 3 | yVal32 ω = (0 : ℝ) + 1} = 1 / 5 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    yVal32, jointWeight32, table32]
  norm_num

private lemma margY1 : jointMeasure32.real {ω : Bool × Fin 3 | yVal32 ω = (1 : ℝ) + 1} = 3 / 10 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    yVal32, jointWeight32, table32]
  norm_num

private lemma margY2 : jointMeasure32.real {ω : Bool × Fin 3 | yVal32 ω = (2 : ℝ) + 1} = 1 / 2 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    yVal32, jointWeight32, table32]
  norm_num

private lemma margZ0 : jointMeasure32.real {ω : Bool × Fin 3 | zVal32 ω = (0 : ℝ) + 1} = 1 / 5 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    zVal32, xVal32, yVal32, jointWeight32, table32]
  norm_num

private lemma margZ1 : jointMeasure32.real {ω : Bool × Fin 3 | zVal32 ω = (1 : ℝ) + 1} = 3 / 10 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    zVal32, xVal32, yVal32, jointWeight32, table32]
  norm_num

private lemma margZ2 : jointMeasure32.real {ω : Bool × Fin 3 | zVal32 ω = (2 : ℝ) + 1} = 1 / 2 := by
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    zVal32, xVal32, yVal32, jointWeight32, table32]
  norm_num


private instance jointMeasure32_prob : IsProbabilityMeasure jointMeasure32 := by
  rw [isProbabilityMeasure_iff_real, jointMeasure32_real_apply]
  have : (∑ ω : Bool × Fin 3,
      (Set.univ : Set (Bool × Fin 3)).indicator jointWeight32 ω) = 1 := by
    simpa [Set.indicator] using sum_all_weights
  rw [this]

private lemma jointPoint00 : jointPoint32 0 0 = 1 / 10 := by
  unfold jointPoint32
  change jointMeasure32.real
    {ω : Bool × Fin 3 | xVal32 ω = ((0 : Fin 2).val : ℝ) ∧
      yVal32 ω = ((0 : Fin 3).val : ℝ) + 1} = 1 / 10
  rw [jointMeasure32_real_apply]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Set.indicator,
    xVal32, yVal32, jointWeight32, table32]

private lemma integral_zVal32 : ∫ ω, zVal32 ω ∂jointMeasure32 = 23 / 10 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    jointMeasure32_real_singleton, zVal32, xVal32, yVal32, jointWeight32, table32,
    smul_eq_mul]
  norm_num

private lemma integral_zVal32_sq :
    ∫ ω, (zVal32 ω) ^ 2 ∂jointMeasure32 = 59 / 10 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    jointMeasure32_real_singleton, zVal32, xVal32, yVal32, jointWeight32, table32,
    smul_eq_mul]
  norm_num

private lemma zVal32_memLp : MemLp zVal32 2 jointMeasure32 := by
  refine memLp_of_bounded (a := (1 : ℝ)) (b := (3 : ℝ)) ?_
    (Measurable.of_discrete.aestronglyMeasurable) 2
  filter_upwards with ω
  have hx : 0 ≤ xVal32 ω ∧ xVal32 ω ≤ 1 := by
    unfold xVal32
    split_ifs <;> norm_num
  have hy : (1 : ℝ) ≤ yVal32 ω ∧ yVal32 ω ≤ 3 := by
    unfold yVal32
    have hlt : ω.2.val < 3 := ω.2.isLt
    have hle : ω.2.val ≤ 2 := by omega
    have hleR : (ω.2.val : ℝ) ≤ 2 := by exact_mod_cast hle
    have hnonneg : (0 : ℝ) ≤ (ω.2.val : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  unfold zVal32
  constructor
  · exact le_trans hy.1 (le_max_right _ _)
  · exact max_le (by linarith [hx.2]) hy.2

private lemma variance_zVal32 : variance zVal32 jointMeasure32 = 61 / 100 := by
  have hv := variance_eq_sub (μ := jointMeasure32) zVal32_memLp
  rw [hv]
  have hsq : ∫ ω, (zVal32 ^ 2) ω ∂jointMeasure32 =
      ∫ ω, (zVal32 ω) ^ 2 ∂jointMeasure32 := by
    rfl
  rw [hsq, integral_zVal32_sq, integral_zVal32]
  norm_num

theorem p3_2_1 : p3_2_1_stmt := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [margX32] using margX0
  · simpa [margX32] using margX1
  · simpa [margY32] using margY0
  · simpa [margY32] using margY1
  · simpa [margY32] using margY2
  · intro h
    have h00 := h 0 0
    rw [jointPoint00] at h00
    have hx0 : margX32 0 = 2 / 5 := by simpa [margX32] using margX0
    have hy0 : margY32 0 = 1 / 5 := by simpa [margY32] using margY0
    rw [hx0, hy0] at h00
    norm_num at h00

theorem p3_2_2 : p3_2_2_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [margZ32] using margZ0
  · simpa [margZ32] using margZ1
  · simpa [margZ32] using margZ2

theorem p3_2_3 : p3_2_3_stmt := variance_zVal32

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2, p3_2_3⟩

end

end awesome_exams.ma212.final.y2023_spring.p3_2
