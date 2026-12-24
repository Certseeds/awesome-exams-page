module

public import awesome_exams.ma212.final.y2022_fall.p3_5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

public section

private lemma continuous_cdf_of_nullSingleton {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (ProbabilityTheory.cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmeasure : (ProbabilityTheory.cdf μ).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    exact MeasureTheory.measure_singleton x
  have hsing := StieltjesFunction.measure_singleton (ProbabilityTheory.cdf μ) x
  rw [hmeasure] at hsing
  have hdiff_le : ((ProbabilityTheory.cdf μ) x) -
      Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x ≤ 0 := by
    exact ENNReal.ofReal_eq_zero.mp hsing.symm
  have hdiff_ge : 0 ≤ ((ProbabilityTheory.cdf μ) x) -
      Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x := by
    apply sub_nonneg.mpr
    exact (ProbabilityTheory.monotone_cdf μ).leftLim_le le_rfl
  have hleft : Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x =
      (ProbabilityTheory.cdf μ) x := by linarith
  have hcont_left : ContinuousWithinAt (fun y => (ProbabilityTheory.cdf μ) y)
      (Set.Iio x) x := by
    exact (Monotone.continuousWithinAt_Iio_iff_leftLim_eq
      (ProbabilityTheory.monotone_cdf μ)).mpr hleft
  have hcont_right : ContinuousWithinAt (fun y => (ProbabilityTheory.cdf μ) y)
      (Set.Ici x) x := (ProbabilityTheory.cdf μ).right_continuous x
  have hunion := hcont_left.union hcont_right
  rw [Set.Iio_union_Ici] at hunion
  exact (continuousWithinAt_univ _ _).mp hunion

private lemma exists_cdf_eq_of_continuous {μ : Measure ℝ}
    (hcont : Continuous (ProbabilityTheory.cdf μ))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ q, ProbabilityTheory.cdf μ q = p := by
  have hbot : ∀ᶠ x in Filter.atBot, (ProbabilityTheory.cdf μ) x < p :=
    (ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp0)
  have htop : ∀ᶠ x in Filter.atTop, p < (ProbabilityTheory.cdf μ) x :=
    (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp1)
  rcases Filter.eventually_atBot.mp hbot with ⟨a, ha⟩
  rcases Filter.eventually_atTop.mp htop with ⟨b, hb⟩
  have hab : a ≤ b := by
    by_contra h
    have hba : b ≤ a := le_of_not_ge h
    have h1 : (ProbabilityTheory.cdf μ) b < p := ha b hba
    have h2 : p < (ProbabilityTheory.cdf μ) b := hb b le_rfl
    linarith
  have hmem : p ∈ Set.Icc ((ProbabilityTheory.cdf μ) a) ((ProbabilityTheory.cdf μ) b) := by
    constructor
    · have := ha a le_rfl; linarith
    · have := hb b le_rfl; linarith
  have hivt := intermediate_value_Icc hab hcont.continuousOn hmem
  rcases hivt with ⟨q, _, hq⟩
  exact ⟨q, hq⟩

private lemma mul_ofReal_cdf_eq_measure_Iic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (x : ℝ) :
    μ Set.univ * ENNReal.ofReal (ProbabilityTheory.cdf μ x) = μ (Set.Iic x) := by
  let ρ : Measure (Unit × ℝ) := (Measure.dirac Unit.unit).prod μ
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have h := ProbabilityTheory.lintegral_condCDF ρ x
  have hfst : ρ.fst = μ Set.univ • (Measure.dirac Unit.unit : Measure Unit) := by
    simp only [ρ, Measure.fst, Measure.map_fst_prod]
  rw [hfst] at h
  have hleft : (∫⁻ a : Unit, ENNReal.ofReal (ProbabilityTheory.condCDF ρ a x)
      ∂(μ Set.univ • (Measure.dirac Unit.unit : Measure Unit))) =
      μ Set.univ * ENNReal.ofReal (ProbabilityTheory.cdf μ x) := by
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac]
    rfl
  rw [hleft] at h
  have hright : ρ (Set.univ ×ˢ Set.Iic x) = μ (Set.Iic x) := by
    simp only [ρ, Measure.prod_prod, measure_univ, one_mul]
  rw [hright] at h
  exact h

private lemma cdf_normalized {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hC0 : μ Set.univ ≠ 0) {x : ℝ} :
    ProbabilityTheory.cdf μ x =
      ProbabilityTheory.cdf ((μ Set.univ)⁻¹ • μ) x := by
  let C : ℝ≥0∞ := μ Set.univ
  have hCtop : C ≠ ∞ := measure_ne_top μ Set.univ
  have : IsProbabilityMeasure (C⁻¹ • μ) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hC0 hCtop
  rw [ProbabilityTheory.cdf_eq_real (μ := C⁻¹ • μ) x]
  rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hCpos : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  have hmain := mul_ofReal_cdf_eq_measure_Iic (μ := μ) x
  have hto := congrArg ENNReal.toReal hmain
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg μ x)] at hto
  have hto' : C.toReal * (ProbabilityTheory.cdf μ x) =
      (μ (Set.Iic x)).toReal := hto
  rw [ENNReal.toReal_inv, ← hto']
  field_simp [hCpos.ne']

private lemma continuous_cdf_of_finite_noAtoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hC0 : μ Set.univ ≠ 0) [NullSingletonClass μ] :
    Continuous (ProbabilityTheory.cdf μ) := by
  let C : ℝ≥0∞ := μ Set.univ
  let ν : Measure ℝ := C⁻¹ • μ
  have hCtop : C ≠ ∞ := measure_ne_top μ Set.univ
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hC0 hCtop
  have : NullSingletonClass ν := by
    constructor
    intro x
    simp only [ν, Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero]
  have hfun : (fun x => (ProbabilityTheory.cdf μ) x) =
      fun x => (ProbabilityTheory.cdf ν) x := by
    funext x
    exact cdf_normalized (μ := μ) hC0 (x := x)
  change Continuous (fun x => (ProbabilityTheory.cdf μ) x)
  rw [hfun]
  exact continuous_cdf_of_nullSingleton

private lemma studentTPDF18_eq (x : ℝ) :
    studentTPDF 18 x =
      (Real.Gamma (19 / 2) / (Real.sqrt (18 * Real.pi) * Real.Gamma 9)) *
        (1 + x ^ 2 / 18) ^ (-(19 / 2 : ℝ)) := by
  unfold studentTPDF
  norm_num

private lemma studentTPDF18_nonneg (x : ℝ) : 0 ≤ studentTPDF 18 x := by
  rw [studentTPDF18_eq x]
  apply mul_nonneg
  · apply div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
    apply mul_nonneg
    · exact Real.sqrt_nonneg _
    · exact (Real.Gamma_pos_of_pos (by norm_num)).le
  · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2 / 18) _

private lemma studentTPDF18_pos (x : ℝ) : 0 < studentTPDF 18 x := by
  rw [studentTPDF18_eq x]
  apply mul_pos
  · apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
    apply mul_pos
    · apply Real.sqrt_pos.mpr; positivity
    · exact Real.Gamma_pos_of_pos (by norm_num)
  · exact Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2 / 18) _

private lemma rpow_student_bound (x : ℝ) :
    (1 + x ^ 2 / 18) ^ (-(19 / 2 : ℝ)) ≤
      (18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ)) := by
  have hnorm : ‖x‖ ^ 2 = x ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hbase_pos : 0 < (1 + ‖x‖ ^ 2) / 18 := by positivity
  have hge : (1 + ‖x‖ ^ 2) / 18 ≤ 1 + x ^ 2 / 18 := by
    rw [hnorm]; norm_num; nlinarith [sq_nonneg x]
  have hr : (-(19 / 2 : ℝ)) ≤ 0 := by norm_num
  have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hge hr
  have h2 : ((1 + ‖x‖ ^ 2) / 18) ^ (-(19 / 2 : ℝ)) =
      (18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by norm_num) (-(19 / 2 : ℝ))]
    have h18 : (18 : ℝ) ^ (-(19 / 2 : ℝ)) = ((18 : ℝ) ^ (19 / 2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 18) (19 / 2 : ℝ)]
    rw [h18, div_inv_eq_mul]
    ring
  rwa [h2] at h1

private lemma measurable_studentTPDF18 :
    Measurable (fun x : ℝ => studentTPDF 18 x) := by
  have hfun : (fun x : ℝ => studentTPDF 18 x) =
      fun x => (Real.Gamma (19 / 2) /
        (Real.sqrt (18 * Real.pi) * Real.Gamma 9)) *
          (1 + x ^ 2 / 18) ^ (-(19 / 2 : ℝ)) := by
    funext x; exact studentTPDF18_eq x
  rw [hfun]
  fun_prop

private lemma integrable_studentTPDF18 :
    Integrable (fun x : ℝ => studentTPDF 18 x) volume := by
  let C : ℝ := Real.Gamma (19 / 2) / (Real.sqrt (18 * Real.pi) * Real.Gamma 9)
  have hCpos : 0 < C := by
    dsimp [C]
    apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
    apply mul_pos
    · apply Real.sqrt_pos.mpr; positivity
    · exact Real.Gamma_pos_of_pos (by norm_num)
  have hbase : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(19 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 19) (by norm_num)
  have hpow : (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ))) =
      fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(19 : ℝ) / 2) := by
    funext x
    congr 1
    ring
  have hbase' : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ))) volume := by
    rw [hpow]; exact hbase
  have hg : Integrable (fun x : ℝ =>
      C * ((18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ)))) volume :=
    (hbase'.const_mul ((18 : ℝ) ^ (19 / 2 : ℝ))).const_mul C
  refine Integrable.mono' hg (measurable_studentTPDF18.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (studentTPDF18_nonneg x), studentTPDF18_eq x]
  calc C * (1 + x ^ 2 / 18) ^ (-(19 / 2 : ℝ))
      ≤ C * ((18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ))) := by
        gcongr
        exact rpow_student_bound x
    _ = C * ((18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ))) := rfl

private lemma finite_studentT18 : IsFiniteMeasure (studentT 18) := by
  unfold studentT
  apply MeasureTheory.isFiniteMeasure_withDensity
  exact ne_of_lt (Integrable.lintegral_lt_top integrable_studentTPDF18)

private lemma studentT18_univ_ne_zero : (studentT 18) Set.univ ≠ 0 := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (studentTPDF 18 x)) :=
    Measurable.ennreal_ofReal measurable_studentTPDF18
  have hsup : Function.support (fun x : ℝ => ENNReal.ofReal (studentTPDF 18 x)) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (studentTPDF18_pos x))
  rw [studentT, MeasureTheory.withDensity_apply' _ Set.univ,
    MeasureTheory.setLIntegral_univ]
  apply ne_of_gt
  rw [MeasureTheory.lintegral_pos_iff_support hmeas, hsup, Real.volume_univ]
  simp

private lemma fisherFPDF99_eq (x : ℝ) :
    fisherFPDF 9 9 x =
      if 0 < x then
        (Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2))) *
          x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)
      else 0 := by
  unfold fisherFPDF
  norm_num

private lemma fisherFPDF99_nonneg (x : ℝ) : 0 ≤ fisherFPDF 9 9 x := by
  rw [fisherFPDF99_eq x]
  split_ifs with hx
  · apply mul_nonneg
    · apply mul_nonneg
      · apply div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
        exact mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
          (Real.Gamma_pos_of_pos (by norm_num)).le
      · exact Real.rpow_nonneg (le_of_lt hx) _
    · exact Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) _
  · rfl

private lemma fisherFPDF99_pos {x : ℝ} (hx : 0 < x) : 0 < fisherFPDF 9 9 x := by
  rw [fisherFPDF99_eq x, if_pos hx]
  apply mul_pos
  · apply mul_pos
    · apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
      exact mul_pos (Real.Gamma_pos_of_pos (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num))
    · exact Real.rpow_pos_of_pos hx _
  · exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _

private lemma fisherFPDF99_bound (x : ℝ) :
    fisherFPDF 9 9 x ≤
      (2 * (Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2)))) *
        (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
  set C : ℝ := Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2)) with hC
  have hCpos : 0 < C := by
    rw [hC]
    apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
    exact mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))
  rw [fisherFPDF99_eq x]
  by_cases hxpos : 0 < x
  · rw [if_pos hxpos]
    have hnorm : ‖x‖ ^ 2 = x ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    change C * x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ) ≤
      (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)
    by_cases hxle : x ≤ 1
    · have hxpow : x ^ (7 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hxpos) hxle (by norm_num)
      have hx1pow : (1 + x) ^ (-9 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hprod : x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ) ≤ 1 := by
        calc x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)
            ≤ 1 * 1 := by
              exact mul_le_mul hxpow hx1pow (Real.rpow_nonneg (by linarith) _) zero_le_one
          _ = 1 := by ring
      have hCbound : (1 : ℝ) ≤ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
        have habs : ‖x‖ ^ 2 ≤ 1 := by
          rw [hnorm]
          nlinarith [hxpos, hxle]
        have hbase_le : 1 + ‖x‖ ^ 2 ≤ 2 := by linarith
        have hbase_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
        have hinv : (2 : ℝ) ^ (-1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)
        have h2inv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
        rw [h2inv] at hinv
        linarith
      calc C * x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)
          = C * (x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)) := by ring
        _ ≤ C * 1 := by
            exact mul_le_mul_of_nonneg_left hprod hCpos.le
        _ = C := by ring
        _ ≤ (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
            nlinarith [mul_le_mul_of_nonneg_left hCbound hCpos.le]
    · have hxge : 1 ≤ x := le_of_lt (not_le.mp hxle)
      have hx1pow : (1 + x) ^ (-9 : ℝ) ≤ x ^ (-9 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by norm_num)
      have hprod : x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ) ≤
          x ^ (7 / 2 : ℝ) * x ^ (-9 : ℝ) :=
        mul_le_mul_of_nonneg_left hx1pow (Real.rpow_nonneg (le_of_lt hxpos) _)
      have hcomb : x ^ (7 / 2 : ℝ) * x ^ (-9 : ℝ) = x ^ (-(11 / 2) : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        norm_num
      have hpow2 : x ^ (-(11 / 2) : ℝ) ≤ x ^ (-2 : ℝ) := by
        rcases eq_or_lt_of_le hxge with rfl | hxgt
        · norm_num
        · exact (Real.rpow_le_rpow_left_iff hxgt).mpr (by norm_num)
      have hx2bound : x ^ (-2 : ℝ) ≤ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
        have hbase_le : 1 + ‖x‖ ^ 2 ≤ 2 * x ^ 2 := by
          rw [hnorm]; nlinarith [sq_nonneg x, hxge]
        have hbase_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
        have hinv : (2 * x ^ 2) ^ (-1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)
        have hmul : (2 * x ^ 2) ^ (-1 : ℝ) = (1 / 2) * x ^ (-2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg x)]
          have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
          have hx2eq : (x ^ 2) ^ (-1 : ℝ) = x ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast x 2]
            have hm := Real.rpow_mul (le_of_lt hxpos) (2 : ℝ) (-1 : ℝ)
            have hnormexp : (2 : ℝ) * (-1) = -2 := by norm_num
            rw [hnormexp] at hm
            exact hm.symm
          rw [h2, hx2eq]
        rw [hmul] at hinv
        linarith
      calc C * x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)
          = C * (x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)) := by ring
        _ ≤ C * (x ^ (7 / 2 : ℝ) * x ^ (-9 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hprod hCpos.le
        _ = C * x ^ (-(11 / 2) : ℝ) := by rw [hcomb]
        _ ≤ C * x ^ (-2 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow2 hCpos.le
        _ ≤ C * (2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hx2bound hCpos.le
        _ = (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by ring
  · rw [if_neg hxpos]
    have hposR : 0 < (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by positivity
    linarith

private lemma measurable_fisherFPDF99 :
    Measurable (fun x : ℝ => fisherFPDF 9 9 x) := by
  have hfun : (fun x : ℝ => fisherFPDF 9 9 x) =
      fun x => if 0 < x then
        (Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2))) *
          x ^ (7 / 2 : ℝ) * (1 + x) ^ (-9 : ℝ)
      else 0 := by
    funext x; exact fisherFPDF99_eq x
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma integrable_fisherFPDF99 :
    Integrable (fun x : ℝ => fisherFPDF 9 9 x) volume := by
  set C : ℝ := Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2)) with hC
  have hCpos : 0 < C := by
    rw [hC]
    apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
    exact mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))
  have hbase : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  have hbase' : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) volume := by
    simpa using hbase
  have hg : Integrable (fun x : ℝ =>
      (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) volume :=
    hbase'.const_mul (2 * C)
  refine Integrable.mono' hg (measurable_fisherFPDF99.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (fisherFPDF99_nonneg x)]
  exact fisherFPDF99_bound x

private lemma finite_fisherF99 : IsFiniteMeasure (fisherF 9 9) := by
  unfold fisherF
  apply MeasureTheory.isFiniteMeasure_withDensity
  exact ne_of_lt (Integrable.lintegral_lt_top integrable_fisherFPDF99)

private lemma fisherF99_univ_ne_zero : (fisherF 9 9) Set.univ ≠ 0 := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (fisherFPDF 9 9 x)) :=
    Measurable.ennreal_ofReal measurable_fisherFPDF99
  have hsup : Function.support (fun x : ℝ => ENNReal.ofReal (fisherFPDF 9 9 x)) =
      Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Function.mem_support, Set.mem_Ioi]
    constructor
    · intro hne
      by_contra hle
      exact hne (by
        rw [fisherFPDF99_eq x, if_neg (not_lt.mpr (le_of_not_gt hle)), ENNReal.ofReal_zero])
    · intro hx
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (fisherFPDF99_pos hx))
  rw [fisherF, MeasureTheory.withDensity_apply' _ Set.univ,
    MeasureTheory.setLIntegral_univ]
  apply ne_of_gt
  rw [MeasureTheory.lintegral_pos_iff_support hmeas, hsup]
  rw [Real.volume_Ioi]
  simp

private lemma fisherFPDF99_inv_real {u : ℝ} (hu : 0 < u) :
    fisherFPDF 9 9 (1 / u) = u ^ (2 : ℝ) * fisherFPDF 9 9 u := by
  rw [fisherFPDF99_eq, if_pos (one_div_pos.mpr hu), fisherFPDF99_eq, if_pos hu]
  set C : ℝ := Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2)) with hC
  change C * (1 / u) ^ (7 / 2 : ℝ) * (1 + 1 / u) ^ (-9 : ℝ) =
    u ^ (2 : ℝ) * (C * u ^ (7 / 2 : ℝ) * (1 + u) ^ (-9 : ℝ))
  have hu0 : 0 ≤ u := le_of_lt hu
  have hinv : (1 / u : ℝ) = u⁻¹ := one_div u
  rw [hinv, Real.inv_rpow hu0 (7 / 2 : ℝ)]
  have hbase : (1 + u⁻¹ : ℝ) = (1 + u) / u := by field_simp [hu.ne']; ring
  rw [hbase, Real.div_rpow (by linarith) hu0 (-9 : ℝ)]
  have hnum : ((1 + u) ^ (-9 : ℝ)) / u ^ (-9 : ℝ) =
      (1 + u) ^ (-9 : ℝ) * u ^ (9 : ℝ) := by
    have hupos : 0 < u := hu
    have hnegexp : u ^ (-9 : ℝ) = (u ^ (9 : ℝ))⁻¹ := by
      rw [Real.rpow_neg hu0 (9 : ℝ)]
    rw [hnegexp, div_inv_eq_mul]
  rw [hnum]
  have hpowinv : (u ^ (7 / 2 : ℝ))⁻¹ = u ^ (-(7 / 2) : ℝ) := by
    rw [Real.rpow_neg hu0 (7 / 2 : ℝ)]
  rw [hpowinv]
  have hmul : u ^ (-(7 / 2) : ℝ) * (u ^ (9 : ℝ)) = u ^ (11 / 2 : ℝ) := by
    rw [← Real.rpow_add hu]
    congr 1; norm_num
  -- rewrite LHS product reorder
  calc C * u ^ (-(7 / 2) : ℝ) * ((1 + u) ^ (-9 : ℝ) * u ^ (9 : ℝ))
      = C * (u ^ (-(7 / 2) : ℝ) * u ^ (9 : ℝ)) * (1 + u) ^ (-9 : ℝ) := by ring
    _ = C * u ^ (11 / 2 : ℝ) * (1 + u) ^ (-9 : ℝ) := by rw [hmul]
    _ = u ^ (2 : ℝ) * (C * u ^ (7 / 2 : ℝ) * (1 + u) ^ (-9 : ℝ)) := by
      rw [show (11 / 2 : ℝ) = 2 + 7 / 2 by norm_num, Real.rpow_add hu]
      ac_rfl

private lemma fisher_pdf_inv_factor {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal |-(u ^ 2)⁻¹| * ENNReal.ofReal (fisherFPDF 9 9 (1 / u)) =
      ENNReal.ofReal (fisherFPDF 9 9 u) := by
  have hu2pos : 0 < u ^ 2 := pow_pos hu 2
  have habs : |-(u ^ 2)⁻¹| = (u ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr hu2pos)]
  rw [habs, fisherFPDF99_inv_real hu]
  have hnonneg1 : 0 ≤ (u ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg u)
  rw [← ENNReal.ofReal_mul hnonneg1]
  congr 1
  field_simp [hu2pos.ne']
  rw [Real.rpow_two u]

private lemma fisherFPDF99_of_nonpos {t : ℝ} (ht : t ≤ 0) : fisherFPDF 9 9 t = 0 := by
  rw [fisherFPDF99_eq t, if_neg (not_lt.mpr ht)]

private lemma inv_image_Ici {x : ℝ} (hx : 0 < x) :
    (fun u : ℝ => u⁻¹) '' Set.Ici x = Set.Ioc (0 : ℝ) x⁻¹ := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hupos : 0 < u := lt_of_lt_of_le hx hu
    refine ⟨inv_pos.mpr hupos, ?_⟩
    exact (inv_le_inv₀ hupos hx).mpr hu
  · rintro ⟨ht0, htx⟩
    refine ⟨t⁻¹, ?_, inv_inv t⟩
    exact (le_inv_comm₀ ht0 hx).mp htx

private lemma lintegral_pdf_Ioc_eq_Ici {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Set.Ioc (0 : ℝ) x⁻¹, ENNReal.ofReal (fisherFPDF 9 9 t) =
      ∫⁻ u in Set.Ici x, ENNReal.ofReal (fisherFPDF 9 9 u) := by
  have hderiv : ∀ u ∈ Set.Ici x,
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(u ^ 2)⁻¹) (Set.Ici x) u := by
    intro u hu
    exact (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le hx hu))).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => u⁻¹) (Set.Ici x) := by
    intro a _ b _ hab
    simpa using congrArg Inv.inv hab
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Set.Ici x) (f := fun u : ℝ => u⁻¹) (f' := fun u : ℝ => -(u ^ 2)⁻¹)
    measurableSet_Ici hderiv hinj (fun t : ℝ => ENNReal.ofReal (fisherFPDF 9 9 t))
  rw [inv_image_Ici hx] at h
  rw [h]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ici
  intro u hu
  have hupos : 0 < u := lt_of_lt_of_le hx hu
  simpa only [one_div] using fisher_pdf_inv_factor hupos

private lemma measure_fisherF_Iic {y : ℝ} (hy : 0 < y) :
    (fisherF 9 9) (Set.Iic y) =
      ∫⁻ t in Set.Ioc (0 : ℝ) y, ENNReal.ofReal (fisherFPDF 9 9 t) := by
  rw [fisherF, MeasureTheory.withDensity_apply' _ (Set.Iic y)]
  have hset : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 0 with ht0 | htpos
      · exact Or.inl ht0
      · exact Or.inr ⟨htpos, ht⟩
    · rintro (ht0 | ⟨_, ht⟩)
      · linarith
      · exact ht
  rw [hset]
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) y) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [Set.mem_Iic] at h1
    simp only [Set.mem_Ioc] at h2
    linarith [h1, h2.1]
  rw [MeasureTheory.lintegral_union measurableSet_Ioc hdisj]
  have hzero : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (fisherFPDF 9 9 t) = 0 := by
    rw [show (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (fisherFPDF 9 9 t)) =
        ∫⁻ t in Set.Iic (0 : ℝ), (0 : ℝ≥0∞) from by
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Iic
      intro t ht
      change ENNReal.ofReal (fisherFPDF 9 9 t) = 0
      rw [fisherFPDF99_of_nonpos ht]
      simp]
    simp
  rw [hzero, zero_add]

private lemma measure_fisherF_Ici_eq_Ioi (x : ℝ) :
    (fisherF 9 9) (Set.Ici x) = (fisherF 9 9) (Set.Ioi x) := by
  haveI : NullSingletonClass (fisherF 9 9) := by unfold fisherF; infer_instance
  have hsub : Set.Ioi x ⊆ Set.Ici x := by
    intro t ht
    change x ≤ t
    exact le_of_lt ht
  have hzero : (fisherF 9 9) (Set.Ici x \ Set.Ioi x) = 0 := by
    have hset : Set.Ici x \ Set.Ioi x = {x} := by
      ext t
      simp only [Set.mem_diff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact le_antisymm (le_of_not_gt h2) h1
      · intro h
        rw [h]
        exact ⟨le_rfl, lt_irrefl x⟩
    rw [hset, MeasureTheory.measure_singleton]
  exact (MeasureTheory.measure_eq_measure_of_null_sdiff hsub hzero).symm

private lemma measure_fisherF_Iic_inv_add {x : ℝ} (hx : 0 < x) :
    (fisherF 9 9) (Set.Iic x⁻¹) + (fisherF 9 9) (Set.Iic x) =
      (fisherF 9 9) Set.univ := by
  have h1 : (fisherF 9 9) (Set.Iic x⁻¹) = ∫⁻ t in Set.Ioc (0 : ℝ) x⁻¹,
      ENNReal.ofReal (fisherFPDF 9 9 t) := by
    have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
    exact measure_fisherF_Iic hxinv
  have h2 : (fisherF 9 9) (Set.Iic x) = ∫⁻ t in Set.Ioc (0 : ℝ) x,
      ENNReal.ofReal (fisherFPDF 9 9 t) := measure_fisherF_Iic hx
  have h3 : (fisherF 9 9) (Set.Ici x) = ∫⁻ u in Set.Ici x,
      ENNReal.ofReal (fisherFPDF 9 9 u) := by
    rw [fisherF, MeasureTheory.withDensity_apply' _ (Set.Ici x)]
  have h4 : (fisherF 9 9) (Set.Ioi x) = ∫⁻ u in Set.Ioi x,
      ENNReal.ofReal (fisherFPDF 9 9 u) := by
    rw [fisherF, MeasureTheory.withDensity_apply' _ (Set.Ioi x)]
  have hsym : (fisherF 9 9) (Set.Iic x⁻¹) = (fisherF 9 9) (Set.Ici x) := by
    rw [h1, h3]
    exact lintegral_pdf_Ioc_eq_Ici hx
  have hsum : (fisherF 9 9) (Set.Iic x) + (fisherF 9 9) (Set.Ioi x) =
      (fisherF 9 9) Set.univ := by
    have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      change t ≤ x at h1
      change x < t at h2
      linarith
    have hunion : Set.Iic x ∪ Set.Ioi x = Set.univ := by
      ext t
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      rcases lt_trichotomy t x with h | rfl | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inl le_rfl
      · exact Or.inr h
    rw [← hunion, MeasureTheory.measure_union hdisj measurableSet_Ioi]
  rw [hsym, measure_fisherF_Ici_eq_Ioi x, add_comm]
  exact hsum

private lemma continuous_cdf_fisherF99 : Continuous (ProbabilityTheory.cdf (fisherF 9 9)) := by
  haveI : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  haveI : NullSingletonClass (fisherF 9 9) := by
    unfold fisherF
    infer_instance
  exact continuous_cdf_of_finite_noAtoms fisherF99_univ_ne_zero

private lemma continuous_cdf_studentT18 : Continuous (ProbabilityTheory.cdf (studentT 18)) := by
  haveI : IsFiniteMeasure (studentT 18) := finite_studentT18
  haveI : NullSingletonClass (studentT 18) := by
    unfold studentT
    infer_instance
  exact continuous_cdf_of_finite_noAtoms studentT18_univ_ne_zero

private lemma measure_fisherF_Iic_zero : (fisherF 9 9) (Set.Iic (0 : ℝ)) = 0 := by
  rw [fisherF, MeasureTheory.withDensity_apply' _ (Set.Iic (0 : ℝ))]
  rw [show (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (fisherFPDF 9 9 t)) =
      ∫⁻ t in Set.Iic (0 : ℝ), (0 : ℝ≥0∞) from by
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_Iic
    intro t ht
    change ENNReal.ofReal (fisherFPDF 9 9 t) = 0
    rw [fisherFPDF99_of_nonpos ht]
    simp]
  simp

private lemma cdf_fisherF99_zero : ProbabilityTheory.cdf (fisherF 9 9) 0 = 0 := by
  haveI : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  have h := mul_ofReal_cdf_eq_measure_Iic (μ := fisherF 9 9) 0
  rw [measure_fisherF_Iic_zero] at h
  have hof : ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) 0) = 0 := by
    by_contra hO
    have hOpos : 0 < ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) 0) :=
      zero_lt_iff.mpr hO
    have hCpos : 0 < (fisherF 9 9) Set.univ :=
      zero_lt_iff.mpr fisherF99_univ_ne_zero
    have hprodpos : 0 < (fisherF 9 9) Set.univ *
        ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) 0) :=
      ENNReal.mul_pos_iff.mpr ⟨hCpos, hOpos⟩
    rw [h] at hprodpos
    exact lt_irrefl 0 hprodpos
  have hle : ProbabilityTheory.cdf (fisherF 9 9) 0 ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
  exact le_antisymm hle (ProbabilityTheory.cdf_nonneg (fisherF 9 9) 0)

private lemma cdf_fisherF_add_inv {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.cdf (fisherF 9 9) x⁻¹ +
      ProbabilityTheory.cdf (fisherF 9 9) x = 1 := by
  haveI : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  let C : ℝ≥0∞ := (fisherF 9 9) Set.univ
  have hC0 : C ≠ 0 := by
    dsimp only [C]
    exact fisherF99_univ_ne_zero
  have hCtop : C ≠ ∞ := by
    dsimp only [C]
    exact measure_ne_top (fisherF 9 9) Set.univ
  have hsum := measure_fisherF_Iic_inv_add hx
  have hc1 := mul_ofReal_cdf_eq_measure_Iic (μ := fisherF 9 9) x⁻¹
  have hc2 := mul_ofReal_cdf_eq_measure_Iic (μ := fisherF 9 9) x
  have hmain : C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) x⁻¹) +
      C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) x) = C := by
    dsimp only [C]
    rw [hc1, hc2]
    exact hsum
  have hfin_le : ∀ y : ℝ, C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) y) ≤ C := by
    intro y
    calc C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) y)
        ≤ C * 1 := by
          gcongr
          exact (ENNReal.ofReal_le_one).mpr (ProbabilityTheory.cdf_le_one (fisherF 9 9) y)
      _ = C := by rw [mul_one]
  have hfin1 : C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) x⁻¹) ≠ ∞ :=
    ne_top_of_le_ne_top hCtop (hfin_le x⁻¹)
  have hfin2 : C * ENNReal.ofReal (ProbabilityTheory.cdf (fisherF 9 9) x) ≠ ∞ :=
    ne_top_of_le_ne_top hCtop (hfin_le x)
  have hto := congrArg ENNReal.toReal hmain
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg (fisherF 9 9) x⁻¹),
    ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg (fisherF 9 9) x)] at hto
  have hCpos : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  have hto' : C.toReal * (ProbabilityTheory.cdf (fisherF 9 9) x⁻¹ +
      ProbabilityTheory.cdf (fisherF 9 9) x) = C.toReal * 1 := by
    rw [mul_one]
    calc C.toReal * (ProbabilityTheory.cdf (fisherF 9 9) x⁻¹ +
          ProbabilityTheory.cdf (fisherF 9 9) x)
        = C.toReal * ProbabilityTheory.cdf (fisherF 9 9) x⁻¹ +
            C.toReal * ProbabilityTheory.cdf (fisherF 9 9) x := by ring
      _ = C.toReal := hto
  exact mul_left_cancel₀ hCpos.ne' hto'

theorem p3_5_2 : p3_5_2_stmt := by
  unfold p3_5_2_stmt
  obtain ⟨qt, hqt⟩ := exists_cdf_eq_of_continuous continuous_cdf_studentT18
    (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 : ℝ) / 40 < 1)
  refine ⟨qt, hqt, ?_⟩
  unfold meanDiffCIEqualVar
  norm_num

theorem p3_5_1 : p3_5_1_stmt := by
  unfold p3_5_1_stmt
  obtain ⟨qhi, hqhi⟩ := exists_cdf_eq_of_continuous continuous_cdf_fisherF99
    (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 : ℝ) / 40 < 1)
  have hqhi_pos : 0 < qhi := by
    by_contra h
    have hle : qhi ≤ 0 := le_of_not_gt h
    have hmono := ProbabilityTheory.monotone_cdf (fisherF 9 9) hle
    rw [cdf_fisherF99_zero, hqhi] at hmono
    norm_num at hmono
  let qlo : ℝ := qhi⁻¹
  have hqlo : IsQuantile (fisherF 9 9) qlo (1 / 40) := by
    dsimp only [IsQuantile, qlo]
    have hadd := cdf_fisherF_add_inv hqhi_pos
    rw [hqhi] at hadd
    linarith
  have hprod : qlo * qhi = 1 := by
    dsimp only [qlo]
    exact inv_mul_cancel₀ hqhi_pos.ne'
  have hCI : varianceRatioCI 0.2 0.4 qlo qhi =
      ((1 / 4 : ℝ) / qhi, (1 / 4 : ℝ) * qhi) := by
    unfold varianceRatioCI
    dsimp only [qlo]
    have hne : qhi ≠ 0 := hqhi_pos.ne'
    ext <;> field_simp [hne] <;> norm_num
  exact ⟨qlo, qhi, hqlo, hqhi, hprod, hCI⟩

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_5
