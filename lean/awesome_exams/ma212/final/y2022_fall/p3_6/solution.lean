module

public import awesome_exams.ma212.final.y2022_fall.p3_6.statement
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_6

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

private noncomputable def C35 : ℝ :=
  Real.Gamma 18 / (Real.sqrt (35 * Real.pi) * Real.Gamma (35 / 2))

private lemma C35_pos : 0 < C35 := by
  unfold C35
  apply div_pos (Real.Gamma_pos_of_pos (by norm_num))
  apply mul_pos
  · apply Real.sqrt_pos.mpr; positivity
  · exact Real.Gamma_pos_of_pos (by norm_num)

private lemma studentTPDF35_eq (x : ℝ) :
    studentTPDF 35 x = C35 * (1 + x ^ 2 / 35) ^ (-18 : ℝ) := by
  unfold studentTPDF C35
  norm_num

private lemma studentTPDF35_nonneg (x : ℝ) : 0 ≤ studentTPDF 35 x := by
  rw [studentTPDF35_eq x]
  exact mul_nonneg C35_pos.le
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2 / 35) _)

private lemma studentTPDF35_pos (x : ℝ) : 0 < studentTPDF 35 x := by
  rw [studentTPDF35_eq x]
  exact mul_pos C35_pos
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2 / 35) _)

private lemma rpow_student35_bound (x : ℝ) :
    (1 + x ^ 2 / 35) ^ (-18 : ℝ) ≤
      (35 : ℝ) ^ (18 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-18 : ℝ) := by
  have hnorm : ‖x‖ ^ 2 = x ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hbase_pos : 0 < (1 + ‖x‖ ^ 2) / 35 := by positivity
  have hge : (1 + ‖x‖ ^ 2) / 35 ≤ 1 + x ^ 2 / 35 := by
    rw [hnorm]; nlinarith [sq_nonneg x]
  have hr : (-18 : ℝ) ≤ 0 := by norm_num
  have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hge hr
  have h2 : ((1 + ‖x‖ ^ 2) / 35) ^ (-18 : ℝ) =
      (35 : ℝ) ^ (18 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-18 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num) (-18 : ℝ)]
    have h35 : (35 : ℝ) ^ (-18 : ℝ) = ((35 : ℝ) ^ (18 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 35) (18 : ℝ)]
    rw [h35, div_inv_eq_mul]
    ring
  rwa [h2] at h1

private lemma measurable_studentTPDF35 :
    Measurable (fun x : ℝ => studentTPDF 35 x) := by
  have hfun : (fun x : ℝ => studentTPDF 35 x) =
      fun x => C35 * (1 + x ^ 2 / 35) ^ (-18 : ℝ) := by
    funext x; exact studentTPDF35_eq x
  rw [hfun]
  fun_prop

private lemma integrable_studentTPDF35 :
    Integrable (fun x : ℝ => studentTPDF 35 x) volume := by
  have hbase : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(36 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 36) (by norm_num)
  have hbase' : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-18 : ℝ)) volume := by
    have hfun : (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-18 : ℝ)) =
        fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(36 : ℝ) / 2) := by
      funext x
      congr 1
      norm_num
    rw [hfun]
    exact hbase
  have hg : Integrable (fun x : ℝ =>
      C35 * ((35 : ℝ) ^ (18 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-18 : ℝ))) volume :=
    (hbase'.const_mul ((35 : ℝ) ^ (18 : ℝ))).const_mul C35
  refine Integrable.mono' hg (measurable_studentTPDF35.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (studentTPDF35_nonneg x), studentTPDF35_eq x]
  exact mul_le_mul_of_nonneg_left (rpow_student35_bound x) C35_pos.le

private lemma finite_studentT35 : IsFiniteMeasure (studentT 35) := by
  unfold studentT
  apply MeasureTheory.isFiniteMeasure_withDensity
  exact ne_of_lt (Integrable.lintegral_lt_top integrable_studentTPDF35)

private lemma studentT35_univ_ne_zero : (studentT 35) Set.univ ≠ 0 := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x)) :=
    Measurable.ennreal_ofReal measurable_studentTPDF35
  have hsup : Function.support (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x)) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (studentTPDF35_pos x))
  rw [studentT, MeasureTheory.withDensity_apply' _ Set.univ,
    MeasureTheory.setLIntegral_univ]
  apply ne_of_gt
  rw [MeasureTheory.lintegral_pos_iff_support hmeas, hsup, Real.volume_univ]
  simp

private lemma continuous_cdf_studentT35 : Continuous (ProbabilityTheory.cdf (studentT 35)) := by
  have : IsFiniteMeasure (studentT 35) := finite_studentT35
  have : NullSingletonClass (studentT 35) := by
    unfold studentT
    infer_instance
  exact continuous_cdf_of_finite_noAtoms studentT35_univ_ne_zero

private lemma studentTPDF35_even (x : ℝ) :
    studentTPDF 35 (-x) = studentTPDF 35 x := by
  rw [studentTPDF35_eq, studentTPDF35_eq]
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq]

private lemma neg_image_Ioi_zero :
    (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change -x < 0
    have hx' : 0 < x := hx
    linarith
  · intro hy
    refine ⟨-y, ?_, by ring⟩
    change 0 < -y
    have hy' : y < 0 := hy
    linarith

private lemma lintegral_pdf_Ioi0_eq_Iio0 :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (studentTPDF 35 x) =
      ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (studentTPDF 35 x) := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => -y) (-1) (Set.Ioi (0 : ℝ)) u := by
    intro u _
    exact ((hasDerivAt_id u).neg).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => -x) (Set.Ioi (0 : ℝ)) := by
    intro a _ b _ hab
    linarith
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => -x) (f' := fun _ : ℝ => (-1 : ℝ))
    measurableSet_Ioi hderiv hinj (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x))
  rw [neg_image_Ioi_zero] at h
  rw [h]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp [studentTPDF35_even]

private lemma measure_studentT35_Ioi0_eq_Iio0 :
    (studentT 35) (Set.Ioi (0 : ℝ)) = (studentT 35) (Set.Iio (0 : ℝ)) := by
  rw [studentT, MeasureTheory.withDensity_apply' _ (Set.Ioi (0 : ℝ)),
    MeasureTheory.withDensity_apply' _ (Set.Iio (0 : ℝ))]
  exact lintegral_pdf_Ioi0_eq_Iio0

private lemma measure_studentT35_Iic0_eq_Iio0 :
    (studentT 35) (Set.Iic (0 : ℝ)) = (studentT 35) (Set.Iio (0 : ℝ)) := by
  have : NullSingletonClass (studentT 35) := by
    unfold studentT
    infer_instance
  have hsub : Set.Iio (0 : ℝ) ⊆ Set.Iic (0 : ℝ) := by
    intro t ht
    change t ≤ 0
    exact le_of_lt ht
  have hzero : (studentT 35) (Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ)) = 0 := by
    have hset : Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) = ({0} : Set ℝ) := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact le_antisymm h1 (le_of_not_gt h2)
      · intro h
        rw [h]
        exact ⟨le_rfl, lt_irrefl 0⟩
    rw [hset, MeasureTheory.measure_singleton]
  exact (MeasureTheory.measure_eq_measure_of_null_sdiff hsub hzero).symm

private lemma studentTPDF35_le_C35 (x : ℝ) :
    studentTPDF 35 x ≤ C35 := by
  rw [studentTPDF35_eq x]
  have hbase : (1 : ℝ) ≤ 1 + x ^ 2 / 35 := by
    have hnonneg : 0 ≤ x ^ 2 / 35 := div_nonneg (sq_nonneg x) (by norm_num)
    linarith
  have hpow : (1 + x ^ 2 / 35) ^ (-18 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  calc C35 * (1 + x ^ 2 / 35) ^ (-18 : ℝ)
      ≤ C35 * 1 := mul_le_mul_of_nonneg_left hpow C35_pos.le
    _ = C35 := by rw [mul_one]

private lemma studentTPDF35_ge_on {x : ℝ} (hxlo : 7 / 5 ≤ x) (hxhi : x ≤ 2) :
    C35 * ((35 : ℝ) / 39) ^ 18 ≤ studentTPDF 35 x := by
  rw [studentTPDF35_eq x]
  have hx2 : x ^ 2 ≤ 4 := by nlinarith [hxlo, hxhi]
  have hdiv : x ^ 2 / 35 ≤ 4 / 35 :=
    div_le_div_of_nonneg_right hx2 (by norm_num : (0 : ℝ) ≤ 35)
  have hbase_le : 1 + x ^ 2 / 35 ≤ 39 / 35 := by linarith
  have hbase_pos : 0 < 1 + x ^ 2 / 35 := by
    have hnonneg : 0 ≤ x ^ 2 / 35 := div_nonneg (sq_nonneg x) (by norm_num)
    linarith
  have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num : (-18 : ℝ) ≤ 0)
  have hconv : (39 / 35 : ℝ) ^ (-18 : ℝ) = ((35 : ℝ) / 39) ^ 18 := by
    rw [show (-18 : ℝ) = -(18 : ℝ) by norm_num]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 39 / 35)]
    rw [Real.rpow_ofNat]
    rw [← inv_pow]
    norm_num
  rw [hconv] at h1
  exact mul_le_mul_of_nonneg_left h1 C35_pos.le

private lemma studentT35_Ioc_le :
    (studentT 35).real (Set.Ioc (0 : ℝ) (7 / 5)) ≤ (7 / 5) * C35 := by
  have : IsFiniteMeasure (studentT 35) := finite_studentT35
  rw [Measure.real_def, studentT, MeasureTheory.withDensity_apply' _ (Set.Ioc (0 : ℝ) (7 / 5))]
  have hle_int : ∫⁻ x in Set.Ioc (0 : ℝ) (7 / 5), ENNReal.ofReal (studentTPDF 35 x) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) (7 / 5), ENNReal.ofReal C35 := by
    apply MeasureTheory.setLIntegral_mono (g := fun _ : ℝ => ENNReal.ofReal C35) measurable_const
    intro x _
    exact ENNReal.ofReal_le_ofReal (studentTPDF35_le_C35 x)
  have hfin_rhs : (∫⁻ x in Set.Ioc (0 : ℝ) (7 / 5), ENNReal.ofReal C35) ≠ ∞ := by
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc (∫⁻ x in Set.Ioc (0 : ℝ) (7 / 5), ENNReal.ofReal (studentTPDF 35 x)).toReal
      ≤ (∫⁻ x in Set.Ioc (0 : ℝ) (7 / 5), ENNReal.ofReal C35).toReal :=
        ENNReal.toReal_mono hfin_rhs hle_int
    _ = (7 / 5) * C35 := by
        rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
        rw [← ENNReal.ofReal_mul C35_pos.le]
        rw [ENNReal.toReal_ofReal (mul_nonneg C35_pos.le (by norm_num : (0 : ℝ) ≤ 7 / 5 - 0))]
        norm_num
        ring

private lemma studentT35_measure_Ioi_ge :
    (3 / 5) * (C35 * ((35 : ℝ) / 39) ^ 18) ≤ (studentT 35).real (Set.Ioi (7 / 5)) := by
  have : IsFiniteMeasure (studentT 35) := finite_studentT35
  let K : ℝ := C35 * ((35 : ℝ) / 39) ^ 18
  change (3 / 5) * K ≤ (studentT 35).real (Set.Ioi (7 / 5))
  have hK_nonneg : 0 ≤ K := mul_nonneg C35_pos.le (by positivity)
  have hsubset : Set.Ioo (7 / 5 : ℝ) 2 ⊆ Set.Ioi (7 / 5 : ℝ) := fun x hx => hx.1
  have hmono : (studentT 35).real (Set.Ioo (7 / 5 : ℝ) 2) ≤
      (studentT 35).real (Set.Ioi (7 / 5 : ℝ)) :=
    MeasureTheory.measureReal_mono hsubset
  have hlow : (3 / 5) * K ≤ (studentT 35).real (Set.Ioo (7 / 5 : ℝ) 2) := by
    rw [Measure.real_def, studentT, MeasureTheory.withDensity_apply' _ (Set.Ioo (7 / 5 : ℝ) 2)]
    have hle_int : ∫⁻ x in Set.Ioo (7 / 5 : ℝ) 2, ENNReal.ofReal K ≤
        ∫⁻ x in Set.Ioo (7 / 5 : ℝ) 2, ENNReal.ofReal (studentTPDF 35 x) := by
      apply MeasureTheory.setLIntegral_mono
        (g := fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x))
        (Measurable.ennreal_ofReal measurable_studentTPDF35)
      intro x hx
      exact ENNReal.ofReal_le_ofReal
        (studentTPDF35_ge_on (le_of_lt hx.1) hx.2.le)
    have hfin_rhs :
        ∫⁻ x in Set.Ioo (7 / 5 : ℝ) 2, ENNReal.ofReal (studentTPDF 35 x) ≠ ∞ := by
      simpa [studentT, MeasureTheory.withDensity_apply'] using
        (measure_ne_top (studentT 35) (Set.Ioo (7 / 5 : ℝ) 2))
    have hto := ENNReal.toReal_mono hfin_rhs hle_int
    calc (3 / 5) * K
        = (∫⁻ x in Set.Ioo (7 / 5 : ℝ) 2, ENNReal.ofReal K).toReal := by
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
          rw [← ENNReal.ofReal_mul hK_nonneg]
          rw [ENNReal.toReal_ofReal
            (mul_nonneg hK_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 7 / 5))]
          norm_num
          ring
      _ ≤ (∫⁻ x in Set.Ioo (7 / 5 : ℝ) 2, ENNReal.ofReal (studentTPDF 35 x)).toReal := hto
  exact le_trans hlow hmono

private lemma cdf_studentT35_at_7_5_lt :
    ProbabilityTheory.cdf (studentT 35) (7 / 5) < 39 / 40 := by
  have : IsFiniteMeasure (studentT 35) := finite_studentT35
  let μ := studentT 35
  let A := μ.real (Set.Ioi (0 : ℝ))
  let B := μ.real (Set.Ioc (0 : ℝ) (7 / 5))
  let T := μ.real (Set.Ioi (7 / 5))
  let CR := μ.real Set.univ
  have hA_Iic : μ.real (Set.Iic (0 : ℝ)) = A := by
    dsimp only [A]
    rw [Measure.real_def, Measure.real_def,
      measure_studentT35_Iic0_eq_Iio0, measure_studentT35_Ioi0_eq_Iio0]
  have hunion0 : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (le_of_lt h)
    · exact Or.inl le_rfl
    · exact Or.inr h
  have hdisj0 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    change t ≤ 0 at h1
    change 0 < t at h2
    linarith
  have hCR_eq : CR = A + A := by
    calc CR = μ.real (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) := by
          dsimp only [CR]
          rw [hunion0]
      _ = μ.real (Set.Iic (0 : ℝ)) + μ.real (Set.Ioi (0 : ℝ)) :=
          MeasureTheory.measureReal_union hdisj0 measurableSet_Ioi
      _ = A + A := by rw [hA_Iic]
  have hsetA : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (7 / 5) ∪ Set.Ioi (7 / 5) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x (7 / 5) with hxle | hxgt
      · exact Or.inl ⟨hx, hxle⟩
      · exact Or.inr hxgt
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_trans (by norm_num : (0 : ℝ) < 7 / 5) hx
  have hdisjBT : Disjoint (Set.Ioc (0 : ℝ) (7 / 5)) (Set.Ioi (7 / 5)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    change 0 < t ∧ t ≤ 7 / 5 at h1
    change 7 / 5 < t at h2
    linarith [h1.2]
  have hA_split : A = B + T := by
    calc A = μ.real (Set.Ioc (0 : ℝ) (7 / 5) ∪ Set.Ioi (7 / 5)) := by
          dsimp only [A]
          rw [hsetA]
      _ = μ.real (Set.Ioc (0 : ℝ) (7 / 5)) + μ.real (Set.Ioi (7 / 5)) :=
          MeasureTheory.measureReal_union hdisjBT measurableSet_Ioi
  have hB_le : B ≤ (7 / 5) * C35 := by
    dsimp only [B, μ]
    exact studentT35_Ioc_le
  have hT_ge : (3 / 5) * (C35 * ((35 : ℝ) / 39) ^ 18) ≤ T := by
    dsimp only [T, μ]
    exact studentT35_measure_Ioi_ge
  let K : ℝ := C35 * ((35 : ℝ) / 39) ^ 18
  have hrat : (7 : ℝ) < 57 * ((35 : ℝ) / 39) ^ 18 := by norm_num
  have hstrict : (7 / 5) * C35 < 19 * ((3 / 5) * K) := by
    have hm := mul_lt_mul_of_pos_right hrat C35_pos
    dsimp only [K]
    nlinarith [hm]
  have hB_lt_T : B < 19 * T := by
    have hT_ge' : (3 / 5) * K ≤ T := by
      dsimp only [K]
      exact hT_ge
    have hR : 19 * ((3 / 5) * K) ≤ 19 * T :=
      mul_le_mul_of_nonneg_left hT_ge' (by norm_num : (0 : ℝ) ≤ 19)
    exact lt_of_le_of_lt hB_le (lt_of_lt_of_le hstrict hR)
  have h40B : 40 * B < 19 * CR := by
    linarith [hB_lt_T, hA_split, hCR_eq]
  have hCRpos : 0 < CR := by
    dsimp only [CR, μ]
    rw [Measure.real_def]
    exact ENNReal.toReal_pos studentT35_univ_ne_zero (measure_ne_top (studentT 35) Set.univ)
  have hcdf_mul : CR * ProbabilityTheory.cdf μ (7 / 5) = μ.real (Set.Iic (7 / 5)) := by
    have h := mul_ofReal_cdf_eq_measure_Iic (μ := μ) (7 / 5)
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg μ (7 / 5))] at hto
    dsimp only [CR]
    simpa only [Measure.real_def] using hto
  have hsetIic : Set.Iic (7 / 5 : ℝ) = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) (7 / 5) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x 0 with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  have hdisjIic : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) (7 / 5)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    change t ≤ 0 at h1
    change 0 < t ∧ t ≤ 7 / 5 at h2
    linarith [h2.1]
  have hcdf_val : CR * ProbabilityTheory.cdf μ (7 / 5) = A + B := by
    rw [hcdf_mul, hsetIic,
      MeasureTheory.measureReal_union hdisjIic measurableSet_Ioc, hA_Iic]
  have hcdf_val' : CR * ProbabilityTheory.cdf μ (7 / 5) = CR / 2 + B := by
    rw [hcdf_val]
    linarith [hCR_eq]
  have hrhs : CR * (1 / 2 + B / CR) = CR / 2 + B := by
    field_simp [hCRpos.ne']
  have hcdf_eq : ProbabilityTheory.cdf μ (7 / 5) = 1 / 2 + B / CR := by
    apply mul_left_cancel₀ hCRpos.ne'
    rw [hrhs]
    exact hcdf_val'
  have hfrac : B / CR < 19 / 40 := by
    exact (div_lt_div_iff₀ hCRpos (by norm_num : (0 : ℝ) < 40)).mpr (by linarith [h40B])
  rw [hcdf_eq]
  linarith [hfrac]

private lemma studentT35_map_neg :
    (studentT 35).map (fun x : ℝ => -x) = studentT 35 := by
  have : (volume : Measure ℝ).IsNegInvariant := by infer_instance
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x)) :=
    ENNReal.measurable_ofReal.comp measurable_studentTPDF35
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_neg hA, studentT,
    withDensity_apply _ (hA.preimage measurable_neg), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (hA.preimage measurable_neg)]
  have h := lintegral_map (μ := volume)
    (f := A.indicator (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x)))
    (g := fun x : ℝ => -x) (hmeas.indicator hA) measurable_neg
  have hRHS :
      (fun x : ℝ => (A.indicator (fun y : ℝ => ENNReal.ofReal (studentTPDF 35 y))) (-x)) =
        ((fun x : ℝ => -x) ⁻¹' A).indicator
          (fun x : ℝ => ENNReal.ofReal (studentTPDF 35 x)) := by
    funext x
    by_cases hx : -x ∈ A
    · have hx' : x ∈ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', studentTPDF35_even]
    · have hx' : x ∉ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hvol, hRHS] at h
  exact h.symm

private lemma measurable_studentPivot36 (μ0 : ℝ) :
    Measurable (studentPivot36 μ0) := by
  unfold studentPivot36 sampleVariance36 sampleMean36
  fun_prop

private lemma typeI_error_eq_alpha {q μ σ2 : ℝ}
    (hq : IsQuantile (studentT 35) q (39 / 40)) (hqpos : 0 < q)
    (hH0 : H0_36 μ) (hLaw : HasStudentTPivotLaw36 μ σ2) :
    (normalSample36 μ σ2).real (rejectRegion36 q) = alpha36 := by
  let P : Measure (Fin sampleSize36 → ℝ) := normalSample36 μ σ2
  have hP : IsProbabilityMeasure P := by
    dsimp [P, normalSample36]
    infer_instance
  have hLaw' : P.map (studentPivot36 μ) = studentT 35 := hLaw
  have hTprob : IsProbabilityMeasure (studentT 35) := ⟨by
    rw [← hLaw', Measure.map_apply (measurable_studentPivot36 μ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμeq : μ = nullMean36 := hH0
  have hpre : rejectRegion36 q =
      (studentPivot36 μ) ⁻¹' (Set.Iio (-q) ∪ Set.Ioi q) := by
    ext x
    simp only [rejectRegion36, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi, hμeq, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  change P.real (rejectRegion36 q) = alpha36
  rw [hpre, ← map_measureReal_apply (measurable_studentPivot36 μ)
    (measurableSet_Iio.union measurableSet_Ioi), hLaw']
  have hdisj : Disjoint (Set.Iio (-q)) (Set.Ioi q) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Iio] at h1
    simp only [Set.mem_Ioi] at h2
    linarith
  rw [measureReal_union hdisj measurableSet_Ioi]
  have hsymm : (studentT 35).real (Set.Iio (-q)) = (studentT 35).real (Set.Ioi q) := by
    have hneg : (fun x : ℝ => -x) ⁻¹' Set.Ioi q = Set.Iio (-q) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [← hneg, ← map_measureReal_apply measurable_neg measurableSet_Ioi, studentT35_map_neg]
  have htail : (studentT 35).real (Set.Ioi q) = 1 / 40 := by
    have hcomp : Set.Ioi q = (Set.Iic q)ᶜ := by
      ext x
      simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ,
      ← ProbabilityTheory.cdf_eq_real]
    have hq' : ProbabilityTheory.cdf (studentT 35) q = 39 / 40 := hq
    rw [hq']
    norm_num
  rw [hsymm, htail]
  unfold alpha36
  norm_num

theorem p3_6 : p3_6_stmt := by
  unfold p3_6_stmt
  have ht : testStatistic36 36 70 66.5 15 = -7 / 5 := by
    unfold testStatistic36
    norm_num
  have htab : |testStatistic36 36 70 66.5 15| = 7 / 5 := by
    rw [ht]
    norm_num
  have hqex : ∃ q : ℝ, IsQuantile (studentT 35) q (39 / 40) :=
    exists_cdf_eq_of_continuous continuous_cdf_studentT35
      (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 : ℝ) / 40 < 1)
  refine ⟨ht, htab, hqex, ?_⟩
  intro q hq
  have hqgt : (7 / 5 : ℝ) < q := by
    by_contra h
    have hle : q ≤ 7 / 5 := le_of_not_gt h
    have hmono := ProbabilityTheory.monotone_cdf (studentT 35) hle
    rw [hq] at hmono
    have hbound := cdf_studentT35_at_7_5_lt
    linarith
  have hnotrej : ¬ rejectObserved36 q := by
    unfold rejectObserved36 sampleSize36 nullMean36
    rw [htab]
    linarith
  refine ⟨hqgt, hnotrej, ?_⟩
  intro μ σ2 _ hH0 hLaw
  exact typeI_error_eq_alpha hq (by linarith) hH0 hLaw

end

end awesome_exams.ma212.final.y2022_fall.p3_6
