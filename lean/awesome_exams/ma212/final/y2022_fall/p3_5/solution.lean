module

public import awesome_exams.ma212.final.y2022_fall.p3_5.statement
import Mathlib.Tactic.Lemma
import Aesop.Main
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

public section

/-! ### 通用 CDF 连续性与分位数存在性 -/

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
      Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hsing.symm
  have hdiff_ge : 0 ≤ ((ProbabilityTheory.cdf μ) x) -
      Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x :=
    sub_nonneg.mpr ((ProbabilityTheory.monotone_cdf μ).leftLim_le le_rfl)
  have hleft : Function.leftLim (fun y => (ProbabilityTheory.cdf μ) y) x =
      (ProbabilityTheory.cdf μ) x := by linarith
  have hcont_left : ContinuousWithinAt (fun y => (ProbabilityTheory.cdf μ) y)
      (Set.Iio x) x :=
    (Monotone.continuousWithinAt_Iio_iff_leftLim_eq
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
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hC0 hCtop
  rw [ProbabilityTheory.cdf_eq_real (μ := C⁻¹ • μ) x]
  rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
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
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hC0 hCtop
  have : NullSingletonClass ν := by
    constructor
    intro x
    simp only [ν, smul_apply, smul_eq_mul, measure_singleton, mul_zero]
  have hfun : (fun x => (ProbabilityTheory.cdf μ) x) =
      fun x => (ProbabilityTheory.cdf ν) x := by
    funext x
    exact cdf_normalized (μ := μ) hC0 (x := x)
  change Continuous (fun x => (ProbabilityTheory.cdf μ) x)
  rw [hfun]
  exact continuous_cdf_of_nullSingleton

/-! ### `studentT 18` 性质与对称性 -/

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

private lemma studentTPDF18_even (x : ℝ) :
    studentTPDF 18 (-x) = studentTPDF 18 x := by
  rw [studentTPDF18_eq, studentTPDF18_eq]
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq]

private lemma rpow_student_bound (x : ℝ) :
    (1 + x ^ 2 / 18) ^ (-(19 / 2 : ℝ)) ≤
      (18 : ℝ) ^ (19 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(19 / 2 : ℝ)) := by
  have hnorm : ‖x‖ ^ 2 = x ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hbase_pos : 0 < (1 + ‖x‖ ^ 2) / 18 := by positivity
  have hge : (1 + ‖x‖ ^ 2) / 18 ≤ 1 + x ^ 2 / 18 := by
    rw [hnorm]; nlinarith [sq_nonneg x]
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
  exact mul_le_mul_of_nonneg_left (rpow_student_bound x) hCpos.le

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

private lemma continuous_cdf_studentT18 : Continuous (ProbabilityTheory.cdf (studentT 18)) := by
  have : IsFiniteMeasure (studentT 18) := finite_studentT18
  have : NullSingletonClass (studentT 18) := by
    unfold studentT
    infer_instance
  exact continuous_cdf_of_finite_noAtoms studentT18_univ_ne_zero

private lemma studentT18_map_neg :
    (studentT 18).map (fun x : ℝ => -x) = studentT 18 := by
  have : (volume : Measure ℝ).IsNegInvariant := by infer_instance
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (studentTPDF 18 x)) :=
    ENNReal.measurable_ofReal.comp measurable_studentTPDF18
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_neg hA, studentT,
    withDensity_apply _ (hA.preimage measurable_neg), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (hA.preimage measurable_neg)]
  have h := lintegral_map (μ := volume)
    (f := A.indicator (fun x : ℝ => ENNReal.ofReal (studentTPDF 18 x)))
    (g := fun x : ℝ => -x) (hmeas.indicator hA) measurable_neg
  have hRHS :
      (fun x : ℝ => (A.indicator (fun y : ℝ => ENNReal.ofReal (studentTPDF 18 y))) (-x)) =
        ((fun x : ℝ => -x) ⁻¹' A).indicator
          (fun x : ℝ => ENNReal.ofReal (studentTPDF 18 x)) := by
    funext x
    by_cases hx : -x ∈ A
    · have hx' : x ∈ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', studentTPDF18_even]
    · have hx' : x ∉ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hvol, hRHS] at h
  exact h.symm

private lemma studentT18_Icc_quantile {qt : ℝ} (hprob : IsProbabilityMeasure (studentT 18))
    (hqt : IsQuantile (studentT 18) qt (39 / 40)) :
    0 < qt ∧ (studentT 18).real (Set.Icc (-qt) qt) = 19 / 20 := by
  have : IsProbabilityMeasure (studentT 18) := hprob
  have : NullSingletonClass (studentT 18) := by
    unfold studentT
    infer_instance
  have hqic : (studentT 18).real (Set.Iic qt) = 39 / 40 := by
    rw [← ProbabilityTheory.cdf_eq_real]
    exact hqt
  have hneg_real : ∀ {A : Set ℝ}, MeasurableSet A →
      (studentT 18).real ((fun x : ℝ => -x) ⁻¹' A) = (studentT 18).real A := by
    intro A hA
    rw [← map_measureReal_apply measurable_neg hA, studentT18_map_neg]
  have hzero : (studentT 18).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    have hdecomp : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases h0 : x = 0
        · exact Or.inr h0
        · exact Or.inl (lt_of_le_of_ne hx h0)
      · rintro (h | h) <;> linarith
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro x hx hx0
      simp only [Set.mem_Iio] at hx
      simp only [Set.mem_singleton_iff] at hx0
      linarith
    have hsing : (studentT 18).real ({0} : Set ℝ) = 0 := by
      rw [Measure.real_def, measure_singleton]; simp
    have h1 : (studentT 18).real (Set.Iic (0 : ℝ)) = (studentT 18).real (Set.Iio (0 : ℝ)) := by
      rw [hdecomp, measureReal_union hdisj (measurableSet_singleton 0), hsing, add_zero]
    have h2 : (studentT 18).real (Set.Iio (0 : ℝ)) = (studentT 18).real (Set.Ioi (0 : ℝ)) := by
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      rw [← hpre]
      exact hneg_real measurableSet_Ioi
    have h3 : (studentT 18).real (Set.Ioi (0 : ℝ)) =
        1 - (studentT 18).real (Set.Iic (0 : ℝ)) := by
      have hcomp : Set.Ioi (0 : ℝ) = (Set.Iic (0 : ℝ))ᶜ := by ext x; simp
      rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ]
    linarith
  have hqt_pos : 0 < qt := by
    by_contra hnot
    have hle : qt ≤ 0 := le_of_not_gt hnot
    have hmono : (studentT 18).real (Set.Iic qt) ≤ (studentT 18).real (Set.Iic (0 : ℝ)) :=
      measureReal_mono (fun x hx => le_trans hx hle)
    rw [hqic, hzero] at hmono
    norm_num at hmono
  have hIoi : (studentT 18).real (Set.Ioi qt) = 1 / 40 := by
    have hcomp : Set.Ioi qt = (Set.Iic qt)ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, hqic]
    norm_num
  have hIio : (studentT 18).real (Set.Iio (-qt)) = 1 / 40 := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi qt = Set.Iio (-qt) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [← hpre, hneg_real measurableSet_Ioi, hIoi]
  have hsub : Set.Iio (-qt) ⊆ Set.Iic qt := by
    intro x hx
    simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢
    linarith
  have hs := measureReal_sdiff (μ := studentT 18) hsub measurableSet_Iio
  rw [Set.Iic_sdiff_Iio, hqic, hIio] at hs
  exact ⟨hqt_pos, by linarith⟩

/-! ### `fisherF 9 9` 性质、严格单调性与倒数对称性 -/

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
  rw [fisherFPDF99_eq x, ite_eq_left hx]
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
  · rw [ite_eq_left hxpos]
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
            ≤ 1 * 1 := mul_le_mul hxpow hx1pow (Real.rpow_nonneg (by linarith) _) zero_le_one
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
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hprod hCpos.le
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
        _ ≤ C * (x ^ (7 / 2 : ℝ) * x ^ (-9 : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod hCpos.le
        _ = C * x ^ (-(11 / 2) : ℝ) := by rw [hcomb]
        _ ≤ C * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow2 hCpos.le
        _ ≤ C * (2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hx2bound hCpos.le
        _ = (2 * C) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by ring
  · rw [ite_eq_right hxpos]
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
        rw [fisherFPDF99_eq x, ite_eq_right (not_lt.mpr (le_of_not_gt hle)), ENNReal.ofReal_zero])
    · intro hx
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (fisherFPDF99_pos hx))
  rw [fisherF, MeasureTheory.withDensity_apply' _ Set.univ,
    MeasureTheory.setLIntegral_univ]
  apply ne_of_gt
  rw [MeasureTheory.lintegral_pos_iff_support hmeas, hsup, Real.volume_Ioi]
  simp

private lemma fisherFPDF99_inv_real {u : ℝ} (hu : 0 < u) :
    fisherFPDF 9 9 (1 / u) = u ^ (2 : ℝ) * fisherFPDF 9 9 u := by
  rw [fisherFPDF99_eq, ite_eq_left (one_div_pos.mpr hu), fisherFPDF99_eq, ite_eq_left hu]
  set C : ℝ := Real.Gamma 9 / (Real.Gamma (9 / 2) * Real.Gamma (9 / 2))
  have hu0 : 0 ≤ u := le_of_lt hu
  have hinv : (1 / u : ℝ) = u⁻¹ := one_div u
  rw [hinv, Real.inv_rpow hu0 (7 / 2 : ℝ)]
  have hbase : (1 + u⁻¹ : ℝ) = (1 + u) / u := by field_simp [hu.ne']; ring
  rw [hbase, Real.div_rpow (by linarith) hu0 (-9 : ℝ)]
  have hnum : ((1 + u) ^ (-9 : ℝ)) / u ^ (-9 : ℝ) =
      (1 + u) ^ (-9 : ℝ) * u ^ (9 : ℝ) := by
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
  rw [fisherFPDF99_eq t, ite_eq_right (not_lt.mpr ht)]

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
  have : NullSingletonClass (fisherF 9 9) := by unfold fisherF; infer_instance
  have hsub : Set.Ioi x ⊆ Set.Ici x := fun _ ht => le_of_lt ht
  have hzero : (fisherF 9 9) (Set.Ici x \ Set.Ioi x) = 0 := by
    have hset : Set.Ici x \ Set.Ioi x = {x} := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff]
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
      ENNReal.ofReal (fisherFPDF 9 9 t) := measure_fisherF_Iic (inv_pos.mpr hx)
  have h3 : (fisherF 9 9) (Set.Ici x) = ∫⁻ u in Set.Ici x,
      ENNReal.ofReal (fisherFPDF 9 9 u) := by
    rw [fisherF, MeasureTheory.withDensity_apply' _ (Set.Ici x)]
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
  have : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  have : NullSingletonClass (fisherF 9 9) := by
    unfold fisherF
    infer_instance
  exact continuous_cdf_of_finite_noAtoms fisherF99_univ_ne_zero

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
  have : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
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
  have : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  let C : ℝ≥0∞ := (fisherF 9 9) Set.univ
  have hC0 : C ≠ 0 := fisherF99_univ_ne_zero
  have hCtop : C ≠ ∞ := measure_ne_top (fisherF 9 9) Set.univ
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

private lemma cdf_fisherF99_strictMono_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ProbabilityTheory.cdf (fisherF 9 9) a < ProbabilityTheory.cdf (fisherF 9 9) b := by
  have : IsFiniteMeasure (fisherF 9 9) := finite_fisherF99
  have hmeas_pos : 0 < (fisherF 9 9).real (Set.Ioc a b) := by
    rw [Measure.real_def, fisherF, withDensity_apply _ measurableSet_Ioc]
    have hpos_lint : 0 < ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (fisherFPDF 9 9 x) := by
      have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (fisherFPDF 9 9 x)) :=
        Measurable.ennreal_ofReal measurable_fisherFPDF99
      rw [lintegral_pos_iff_support hmeas]
      rw [Measure.restrict_apply']
      · have hsub : Set.Ioc a b ⊆
            Function.support (fun x : ℝ => ENNReal.ofReal (fisherFPDF 9 9 x)) ∩
              Set.Ioc a b := by
          intro x hx
          refine ⟨?_, hx⟩
          simp only [Function.mem_support]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (fisherFPDF99_pos (lt_trans ha hx.1)))
        have hvol : 0 < volume (Set.Ioc a b) := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
        exact lt_of_lt_of_le hvol (measure_mono hsub)
      · exact measurableSet_Ioc
    have hfin : (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (fisherFPDF 9 9 x)) ≠ ∞ := by
      simpa [fisherF, withDensity_apply _ measurableSet_Ioc] using
        measure_ne_top (fisherF 9 9) (Set.Ioc a b)
    exact ENNReal.toReal_pos hpos_lint.ne' hfin
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x a with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hx⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Iic] at h1
    simp only [Set.mem_Ioc] at h2
    linarith [h1, h2.1]
  have hadd : (fisherF 9 9).real (Set.Iic b) =
      (fisherF 9 9).real (Set.Iic a) + (fisherF 9 9).real (Set.Ioc a b) := by
    rw [hsplit, measureReal_union hdisj measurableSet_Ioc]
  have hCpos : 0 < (fisherF 9 9).real Set.univ := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos fisherF99_univ_ne_zero (measure_ne_top _ _)
  have hmul : ∀ y : ℝ, (fisherF 9 9).real Set.univ * ProbabilityTheory.cdf (fisherF 9 9) y =
      (fisherF 9 9).real (Set.Iic y) := by
    intro y
    have h := congrArg ENNReal.toReal (mul_ofReal_cdf_eq_measure_Iic (μ := fisherF 9 9) y)
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg (fisherF 9 9) y)] at h
    simpa only [Measure.real_def] using h
  have hlt_mul : (fisherF 9 9).real Set.univ * ProbabilityTheory.cdf (fisherF 9 9) a <
      (fisherF 9 9).real Set.univ * ProbabilityTheory.cdf (fisherF 9 9) b := by
    rw [hmul a, hmul b, hadd]
    linarith
  exact lt_of_mul_lt_mul_left hlt_mul hCpos.le

private lemma fisherF99_quantile_pos {q p : ℝ} (hp : 0 < p)
    (hq : IsQuantile (fisherF 9 9) q p) : 0 < q := by
  by_contra h
  have hle : q ≤ 0 := le_of_not_gt h
  have hmono := ProbabilityTheory.monotone_cdf (fisherF 9 9) hle
  rw [cdf_fisherF99_zero, hq] at hmono
  linarith

private lemma fisherF99_qlo_mul_qhi {qlo qhi : ℝ}
    (hqlo : IsQuantile (fisherF 9 9) qlo (1 / 40))
    (hqhi : IsQuantile (fisherF 9 9) qhi (39 / 40)) :
    qlo * qhi = 1 := by
  have hqlo_pos : 0 < qlo := fisherF99_quantile_pos (by norm_num) hqlo
  have hqhi_pos : 0 < qhi := fisherF99_quantile_pos (by norm_num) hqhi
  have hinv_cdf : ProbabilityTheory.cdf (fisherF 9 9) qhi⁻¹ = 1 / 40 := by
    have hadd := cdf_fisherF_add_inv hqhi_pos
    rw [hqhi] at hadd
    linarith
  have heq : qlo = qhi⁻¹ := by
    rcases lt_trichotomy qlo qhi⁻¹ with hlt | rfl | hgt
    · have h := cdf_fisherF99_strictMono_pos hqlo_pos hlt
      rw [hqlo, hinv_cdf] at h
      linarith
    · rfl
    · have h := cdf_fisherF99_strictMono_pos (inv_pos.mpr hqhi_pos) hgt
      rw [hqlo, hinv_cdf] at h
      linarith
  rw [heq, inv_mul_cancel₀ hqhi_pos.ne']

/-! ### 正态样本方差几乎处处为正与覆盖概率证明 -/

private lemma sampleVariance10_nonneg (x : Fin 10 → ℝ) :
    0 ≤ sampleVariance 10 x := by
  unfold sampleVariance sampleMean
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma sampleVariance10_null_measure {μ σ2 : ℝ} (hσ2 : 0 < σ2) :
    (normalSample 10 μ σ2) {x : Fin 10 → ℝ | sampleVariance 10 x = 0} = 0 := by
  let v : NNReal := Real.toNNReal σ2
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
  let μseq : Fin 10 → Measure ℝ := fun _ => gaussianReal μ v
  let rest : Measure (Fin 9 → ℝ) := Measure.pi (fun _ : Fin 9 => gaussianReal μ v)
  have : IsProbabilityMeasure (gaussianReal μ v) := inferInstance
  have : IsProbabilityMeasure rest := by dsimp [rest]; infer_instance
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  let i0 : Fin 10 := ⟨0, by norm_num⟩
  let i1 : Fin 10 := ⟨1, by norm_num⟩
  let e : (Fin 10 → ℝ) ≃ᵐ (ℝ × (Fin 9 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 10 => ℝ) i0
  let j0 : Fin 9 := ⟨0, by norm_num⟩
  let Dprod : Set (ℝ × (Fin 9 → ℝ)) := {p | p.1 = p.2 j0}
  have hDprod_meas : MeasurableSet Dprod := by dsimp [Dprod]; measurability
  have hzero_fiber : ∀ a : ℝ, rest (Prod.mk a ⁻¹' Dprod) = 0 := by
    intro a
    have hset : Prod.mk a ⁻¹' Dprod = {b : Fin 9 → ℝ | b j0 = a} := by
      ext b
      simp only [Set.mem_preimage, Dprod, Set.mem_ofPred_eq]
      exact eq_comm
    rw [hset]
    exact Measure.pi_hyperplane (fun _ : Fin 9 => gaussianReal μ v) j0 a
  have hDprod_zero : (gaussianReal μ v).prod rest Dprod = 0 := by
    rw [Measure.prod_apply hDprod_meas]
    simp_rw [hzero_fiber]
    simp
  have hDpre : {x : Fin 10 → ℝ | x i0 = x i1} = e ⁻¹' Dprod := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Dprod]
    have happ : e x = (x i0, fun j : Fin 9 => x (Fin.succAbove i0 j)) := by
      dsimp [e, i0]
      rw [MeasurableEquiv.piFinSuccAbove_apply]
      ext
      · simp [Fin.insertNthEquiv]
      · simp [Fin.insertNthEquiv, Fin.tail]
    rw [happ]
    have hsucc : Fin.succAbove i0 j0 = i1 := by dsimp [i0, j0, i1]
    dsimp only
    rw [hsucc]
  have hmp := measurePreserving_piFinSuccAbove μseq i0
  have hDzero : (Measure.pi μseq) {x : Fin 10 → ℝ | x i0 = x i1} = 0 := by
    rw [hDpre]
    change (Measure.pi μseq) (e ⁻¹' Dprod) = 0
    rw [← e.map_apply Dprod, hmp.map_eq]
    exact hDprod_zero
  have hsub : {x : Fin 10 → ℝ | sampleVariance 10 x = 0} ⊆
      {x : Fin 10 → ℝ | x i0 = x i1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hsum : (∑ i : Fin 10, (x i - sampleMean 10 x) ^ 2) = 0 := by
      unfold sampleVariance at hx
      exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum
    have hx0 : x i0 = sampleMean 10 x := by
      have := sq_eq_zero_iff.mp (hterms i0 (Finset.mem_univ _))
      linarith
    have hx1 : x i1 = sampleMean 10 x := by
      have := sq_eq_zero_iff.mp (hterms i1 (Finset.mem_univ _))
      linarith
    exact hx0.trans hx1.symm
  exact measure_mono_null hsub hDzero

private lemma twoNormalSample_zero_var_null {μ1 σ1sq μ2 σ2sq : ℝ}
    (h1 : 0 < σ1sq) (h2 : 0 < σ2sq) :
    (twoNormalSample 10 10 μ1 σ1sq μ2 σ2sq).real
      {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
        sampleVariance 10 xy.1 = 0 ∨ sampleVariance 10 xy.2 = 0} = 0 := by
  let P1 : Measure (Fin 10 → ℝ) := normalSample 10 μ1 σ1sq
  let P2 : Measure (Fin 10 → ℝ) := normalSample 10 μ2 σ2sq
  have : IsProbabilityMeasure P1 := by dsimp [P1, normalSample]; infer_instance
  have : IsProbabilityMeasure P2 := by dsimp [P2, normalSample]; infer_instance
  let N1 : Set (Fin 10 → ℝ) := {x | sampleVariance 10 x = 0}
  let N2 : Set (Fin 10 → ℝ) := {y | sampleVariance 10 y = 0}
  have hset : {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
      sampleVariance 10 xy.1 = 0 ∨ sampleVariance 10 xy.2 = 0} =
      (N1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ N2) := by
    ext xy
    simp [N1, N2]
  have h1z : (P1.prod P2) (N1 ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, sampleVariance10_null_measure h1, zero_mul]
  have h2z : (P1.prod P2) (Set.univ ×ˢ N2) = 0 := by
    rw [Measure.prod_prod, sampleVariance10_null_measure h2, mul_zero]
  have htot : (P1.prod P2) ((N1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ N2)) = 0 :=
    measure_union_null h1z h2z
  rw [Measure.real_def, twoNormalSample, hset]
  change ((P1.prod P2) ((N1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ N2))).toReal = 0
  rw [htot]
  simp

private lemma measureReal_eq_of_ae_iff {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] (E E' N : Set α)
    (hN : P.real N = 0) (hiff : ∀ x, x ∉ N → (x ∈ E ↔ x ∈ E')) :
    P.real E = P.real E' := by
  have hdiff1 : P.real ((E ∪ N) \ E) = 0 := by
    have hsub : (E ∪ N) \ E ⊆ N := by
      rintro x ⟨hE | hNx, hnotE⟩
      · exact absurd hE hnotE
      · exact hNx
    exact measureReal_mono_null hsub hN
  have hdiff2 : P.real ((E ∪ N) \ E') = 0 := by
    have hsub : (E ∪ N) \ E' ⊆ N := by
      rintro x ⟨hE | hNx, hnotE'⟩
      · by_contra hxN
        exact hnotE' ((hiff x hxN).mp hE)
      · exact hNx
    exact measureReal_mono_null hsub hN
  have hE'sub : E' ⊆ E ∪ N := by
    intro x hxE'
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl ((hiff x hxN).mpr hxE')
  exact (measureReal_eq_measureReal_of_null_sdiff Set.subset_union_left hdiff1).trans
    (measureReal_eq_measureReal_of_null_sdiff hE'sub hdiff2).symm

private lemma measurable_varianceRatioPivot (σ1sq σ2sq : ℝ) :
    Measurable (varianceRatioPivot 10 10 σ1sq σ2sq) := by
  unfold varianceRatioPivot sampleVariance sampleMean
  fun_prop

private lemma measurable_pooledMeanDiffPivot (μ1 μ2 : ℝ) :
    Measurable (pooledMeanDiffPivot 10 10 μ1 μ2) := by
  unfold pooledMeanDiffPivot pooledVariance sampleVariance sampleMean
  fun_prop

private lemma varianceRatio_coverage {qlo qhi μ1 σ1sq μ2 σ2sq : ℝ}
    (hqlo : IsQuantile (fisherF 9 9) qlo (1 / 40))
    (hqhi : IsQuantile (fisherF 9 9) qhi (39 / 40))
    (h1 : 0 < σ1sq) (h2 : 0 < σ2sq)
    (hLaw : HasVarianceRatioPivotLaw 10 10 μ1 σ1sq μ2 σ2sq) :
    (twoNormalSample 10 10 μ1 σ1sq μ2 σ2sq).real
      {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
        let ci := varianceRatioCI
          (Real.sqrt (sampleVariance 10 xy.1))
          (Real.sqrt (sampleVariance 10 xy.2)) qlo qhi
        σ1sq / σ2sq ∈ Set.Icc ci.1 ci.2} = 19 / 20 := by
  let P := twoNormalSample 10 10 μ1 σ1sq μ2 σ2sq
  have : IsProbabilityMeasure P := by
    dsimp [P, twoNormalSample, normalSample]
    infer_instance
  have hLaw' : P.map (varianceRatioPivot 10 10 σ1sq σ2sq) = fisherF 9 9 := hLaw
  have hFprob : IsProbabilityMeasure (fisherF 9 9) := ⟨by
    rw [← hLaw', Measure.map_apply (measurable_varianceRatioPivot σ1sq σ2sq) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : NullSingletonClass (fisherF 9 9) := by unfold fisherF; infer_instance
  have hqlo_pos : 0 < qlo := fisherF99_quantile_pos (by norm_num) hqlo
  have hqhi_pos : 0 < qhi := fisherF99_quantile_pos (by norm_num) hqhi
  have hqle : qlo ≤ qhi := by
    by_contra h
    have hgt : qhi < qlo := lt_of_not_ge h
    have hstrict := cdf_fisherF99_strictMono_pos hqhi_pos hgt
    rw [hqhi, hqlo] at hstrict
    norm_num at hstrict
  let N : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy | sampleVariance 10 xy.1 = 0 ∨ sampleVariance 10 xy.2 = 0}
  let E : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy |
      let ci :=
        varianceRatioCI (Real.sqrt (sampleVariance 10 xy.1))
          (Real.sqrt (sampleVariance 10 xy.2)) qlo qhi
      σ1sq / σ2sq ∈ Set.Icc ci.1 ci.2}
  let E' : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy | varianceRatioPivot 10 10 σ1sq σ2sq xy ∈ Set.Icc qlo qhi}
  have hiff : ∀ xy, xy ∉ N → (xy ∈ E ↔ xy ∈ E') := by
    intro xy hxy
    simp only [N, Set.mem_ofPred_eq, not_or] at hxy
    have hs1_nn : 0 ≤ sampleVariance 10 xy.1 := sampleVariance10_nonneg xy.1
    have hs2_nn : 0 ≤ sampleVariance 10 xy.2 := sampleVariance10_nonneg xy.2
    have hs1_pos : 0 < sampleVariance 10 xy.1 := lt_of_le_of_ne hs1_nn (Ne.symm hxy.1)
    have hs2_pos : 0 < sampleVariance 10 xy.2 := lt_of_le_of_ne hs2_nn (Ne.symm hxy.2)
    have hsq1 : (Real.sqrt (sampleVariance 10 xy.1)) ^ 2 = sampleVariance 10 xy.1 :=
      Real.sq_sqrt hs1_nn
    have hsq2 : (Real.sqrt (sampleVariance 10 xy.2)) ^ 2 = sampleVariance 10 xy.2 :=
      Real.sq_sqrt hs2_nn
    have hpiv : varianceRatioPivot 10 10 σ1sq σ2sq xy =
        (sampleVariance 10 xy.1 / sampleVariance 10 xy.2) / (σ1sq / σ2sq) := by
      unfold varianceRatioPivot
      field_simp [h1.ne', h2.ne', hs2_pos.ne']
    have hrat_pos : 0 < σ1sq / σ2sq := div_pos h1 h2
    simp only [E, E', varianceRatioCI, Set.mem_ofPred_eq, Set.mem_Icc, hsq1, hsq2, hpiv]
    constructor
    · rintro ⟨hlo, hhi⟩
      constructor
      · rw [le_div_iff₀ hrat_pos]
        have h := (le_div_iff₀ hqlo_pos).mp hhi
        linarith
      · rw [div_le_iff₀ hrat_pos]
        have h := (div_le_iff₀ hqhi_pos).mp hlo
        linarith
    · rintro ⟨hlo, hhi⟩
      constructor
      · rw [div_le_iff₀ hqhi_pos]
        have h := (div_le_iff₀ hrat_pos).mp hhi
        linarith
      · rw [le_div_iff₀ hqlo_pos]
        have h := (le_div_iff₀ hrat_pos).mp hlo
        linarith
  change P.real E = 19 / 20
  rw [measureReal_eq_of_ae_iff P E E' N (twoNormalSample_zero_var_null h1 h2) hiff]
  have hmap : P.real E' = (fisherF 9 9).real (Set.Icc qlo qhi) := by
    rw [← hLaw',
      map_measureReal_apply (measurable_varianceRatioPivot σ1sq σ2sq) measurableSet_Icc]
    rfl
  rw [hmap]
  have hsub : Set.Iio qlo ⊆ Set.Iic qhi := fun x hx => le_trans (le_of_lt hx) hqle
  have hs := measureReal_sdiff (μ := fisherF 9 9) hsub measurableSet_Iio
  rw [Set.Iic_sdiff_Iio] at hs
  have hIio : (fisherF 9 9).real (Set.Iio qlo) = (fisherF 9 9).real (Set.Iic qlo) := by
    have hsub' : Set.Iio qlo ⊆ Set.Iic qlo := fun _ hx => le_of_lt hx
    have hdiff : (fisherF 9 9).real (Set.Iic qlo \ Set.Iio qlo) = 0 := by
      have hset : Set.Iic qlo \ Set.Iio qlo = {qlo} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1', h2'⟩; exact le_antisymm h1' (le_of_not_gt h2')
        · rintro rfl; exact ⟨le_rfl, lt_irrefl _⟩
      rw [hset, Measure.real_def, measure_singleton]; simp
    exact measureReal_eq_measureReal_of_null_sdiff hsub' hdiff
  rw [hs, hIio, ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real]
  have hqlo' : ProbabilityTheory.cdf (fisherF 9 9) qlo = 1 / 40 := hqlo
  have hqhi' : ProbabilityTheory.cdf (fisherF 9 9) qhi = 39 / 40 := hqhi
  rw [hqlo', hqhi']
  norm_num

private lemma pooledMeanDiff_coverage {qt μ1 μ2 σsq : ℝ}
    (hqt : IsQuantile (studentT 18) qt (39 / 40)) (hσ : 0 < σsq)
    (hLaw : HasPooledMeanDiffPivotLaw 10 10 μ1 μ2 σsq) :
    (twoNormalSample 10 10 μ1 σsq μ2 σsq).real
      {xy : (Fin 10 → ℝ) × (Fin 10 → ℝ) |
        let ci := meanDiffCIEqualVar 10 10
          (sampleMean 10 xy.1) (sampleMean 10 xy.2)
          (Real.sqrt (sampleVariance 10 xy.1))
          (Real.sqrt (sampleVariance 10 xy.2)) qt
        μ1 - μ2 ∈ Set.Icc ci.1 ci.2} = 19 / 20 := by
  let P := twoNormalSample 10 10 μ1 σsq μ2 σsq
  have : IsProbabilityMeasure P := by
    dsimp [P, twoNormalSample, normalSample]
    infer_instance
  have hLaw' : P.map (pooledMeanDiffPivot 10 10 μ1 μ2) = studentT 18 := hLaw
  have hTprob : IsProbabilityMeasure (studentT 18) := ⟨by
    rw [← hLaw', Measure.map_apply (measurable_pooledMeanDiffPivot μ1 μ2) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let N : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy | sampleVariance 10 xy.1 = 0 ∨ sampleVariance 10 xy.2 = 0}
  let E : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy |
      let ci :=
        meanDiffCIEqualVar 10 10 (sampleMean 10 xy.1) (sampleMean 10 xy.2)
          (Real.sqrt (sampleVariance 10 xy.1))
          (Real.sqrt (sampleVariance 10 xy.2)) qt
      μ1 - μ2 ∈ Set.Icc ci.1 ci.2}
  let E' : Set ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    {xy | pooledMeanDiffPivot 10 10 μ1 μ2 xy ∈ Set.Icc (-qt) qt}
  have hiff : ∀ xy, xy ∉ N → (xy ∈ E ↔ xy ∈ E') := by
    intro xy hxy
    simp only [N, Set.mem_ofPred_eq, not_or] at hxy
    have hs1_nn : 0 ≤ sampleVariance 10 xy.1 := sampleVariance10_nonneg xy.1
    have hs2_nn : 0 ≤ sampleVariance 10 xy.2 := sampleVariance10_nonneg xy.2
    have hs1_pos : 0 < sampleVariance 10 xy.1 := lt_of_le_of_ne hs1_nn (Ne.symm hxy.1)
    have hs2_pos : 0 < sampleVariance 10 xy.2 := lt_of_le_of_ne hs2_nn (Ne.symm hxy.2)
    have hsq1 : (Real.sqrt (sampleVariance 10 xy.1)) ^ 2 = sampleVariance 10 xy.1 :=
      Real.sq_sqrt hs1_nn
    have hsq2 : (Real.sqrt (sampleVariance 10 xy.2)) ^ 2 = sampleVariance 10 xy.2 :=
      Real.sq_sqrt hs2_nn
    have hsp_pos : 0 < pooledVariance 10 10 (sampleVariance 10 xy.1) (sampleVariance 10 xy.2) := by
      unfold pooledVariance
      norm_num
      linarith
    let se : ℝ := Real.sqrt
      (pooledVariance 10 10 (sampleVariance 10 xy.1) (sampleVariance 10 xy.2) *
        (1 / (10 : ℝ) + 1 / (10 : ℝ)))
    have hse_pos : 0 < se := Real.sqrt_pos.mpr (mul_pos hsp_pos (by norm_num))
    simp only [E, E', meanDiffCIEqualVar, pooledMeanDiffPivot, Set.mem_ofPred_eq, Set.mem_Icc,
      hsq1, hsq2]
    change (sampleMean 10 xy.1 - sampleMean 10 xy.2 - qt * se ≤ μ1 - μ2 ∧
        μ1 - μ2 ≤ sampleMean 10 xy.1 - sampleMean 10 xy.2 + qt * se) ↔
      (-qt ≤ (sampleMean 10 xy.1 - sampleMean 10 xy.2 - (μ1 - μ2)) / se ∧
        (sampleMean 10 xy.1 - sampleMean 10 xy.2 - (μ1 - μ2)) / se ≤ qt)
    rw [le_div_iff₀ hse_pos, div_le_iff₀ hse_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  change P.real E = 19 / 20
  rw [measureReal_eq_of_ae_iff P E E' N (twoNormalSample_zero_var_null hσ hσ) hiff]
  have hmap : P.real E' = (studentT 18).real (Set.Icc (-qt) qt) := by
    rw [← hLaw', map_measureReal_apply (measurable_pooledMeanDiffPivot μ1 μ2) measurableSet_Icc]
    rfl
  rw [hmap]
  exact (studentT18_Icc_quantile hTprob hqt).2

/-! ### 主定理 -/

theorem p3_5_1 : p3_5_1_stmt := by
  unfold p3_5_1_stmt
  have hex : ∃ qlo qhi : ℝ,
      IsQuantile (fisherF 9 9) qlo (1 / 40) ∧
        IsQuantile (fisherF 9 9) qhi (39 / 40) := by
    obtain ⟨qhi, hqhi⟩ := exists_cdf_eq_of_continuous continuous_cdf_fisherF99
      (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 : ℝ) / 40 < 1)
    have hqhi_pos : 0 < qhi := fisherF99_quantile_pos (by norm_num) hqhi
    refine ⟨qhi⁻¹, qhi, ?_, hqhi⟩
    dsimp only [IsQuantile]
    have hadd := cdf_fisherF_add_inv hqhi_pos
    rw [hqhi] at hadd
    linarith
  refine ⟨hex, ?_⟩
  intro qlo qhi hqlo hqhi
  have hqhi_pos : 0 < qhi := fisherF99_quantile_pos (by norm_num) hqhi
  have hprod : qlo * qhi = 1 := fisherF99_qlo_mul_qhi hqlo hqhi
  have hqlo_eq : qlo = qhi⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hCI : varianceRatioCI 0.2 0.4 qlo qhi = (1 / (4 * qhi), qhi / 4) := by
    unfold varianceRatioCI
    rw [hqlo_eq]
    have hne : qhi ≠ 0 := hqhi_pos.ne'
    ext <;> field_simp [hne] <;> norm_num
  refine ⟨hprod, hCI, ?_, ?_⟩
  · intro happrox
    rw [hCI]
    have hb := abs_le.mp happrox
    have hlo : 402 / 100 ≤ qhi := by linarith [hb.1]
    have hhi : qhi ≤ 404 / 100 := by linarith [hb.2]
    simp only [Set.mem_Icc]
    constructor
    · constructor
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * qhi)]
        nlinarith
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * qhi)]
        nlinarith
    · constructor <;> linarith
  · intro μ1 σ1sq μ2 σ2sq h1 h2 hLaw
    exact varianceRatio_coverage hqlo hqhi h1 h2 hLaw

theorem p3_5_2 : p3_5_2_stmt := by
  unfold p3_5_2_stmt
  have hex : ∃ qt : ℝ, IsQuantile (studentT 18) qt (39 / 40) :=
    exists_cdf_eq_of_continuous continuous_cdf_studentT18
      (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 : ℝ) / 40 < 1)
  refine ⟨hex, ?_⟩
  intro qt hqt
  have hCI : meanDiffCIEqualVar 10 10 1.64 1.62 0.2 0.4 qt =
      (1 / 50 - qt * Real.sqrt (1 / 50), 1 / 50 + qt * Real.sqrt (1 / 50)) := by
    unfold meanDiffCIEqualVar pooledVariance
    norm_num
  refine ⟨hCI, ?_, ?_⟩
  · intro happrox
    rw [hCI]
    have hb := abs_le.mp happrox
    have hqt_lo : 209 / 100 ≤ qt := by linarith [hb.1]
    have hqt_hi : qt ≤ 211 / 100 := by linarith [hb.2]
    have hsq_lo : (1414 / 10000 : ℝ) ≤ Real.sqrt (1 / 50) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have hsq_hi : Real.sqrt (1 / 50) ≤ 1415 / 10000 := by
      rw [Real.sqrt_le_iff]
      norm_num
    simp only [Set.mem_Icc]
    constructor
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · intro μ1 μ2 σsq hσ hLaw
    exact pooledMeanDiff_coverage hqt hσ hLaw

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_5
