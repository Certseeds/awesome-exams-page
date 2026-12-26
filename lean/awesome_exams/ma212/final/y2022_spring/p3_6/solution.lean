module

public import awesome_exams.ma212.final.y2022_spring.p3_6.statement
import awesome_exams.ma212.sampling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Aesop.Main
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_6

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ProbabilityTheory Topology

public section

/-! ### Part 1: Explicit normalization, CDF, and quantile bounds for $t(8)$ -/

private noncomputable def P3 (u : ℝ) : ℝ :=
  u - u ^ 3 + (3 / 5 : ℝ) * u ^ 5 - (1 / 7 : ℝ) * u ^ 7

private lemma P3_continuous : Continuous P3 := by
  unfold P3
  fun_prop

private lemma P3_hasDerivAt (u : ℝ) : HasDerivAt P3 ((1 - u ^ 2) ^ 3) u := by
  unfold P3
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have h3 : HasDerivAt (fun x : ℝ => (3 / 5 : ℝ) * x ^ 5)
      ((3 / 5 : ℝ) * (5 * u ^ 4)) u := by
    simpa using (hasDerivAt_pow 5 u).const_mul (3 / 5 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => (1 / 7 : ℝ) * x ^ 7)
      ((1 / 7 : ℝ) * (7 * u ^ 6)) u := by
    simpa using (hasDerivAt_pow 7 u).const_mul (1 / 7 : ℝ)
  have h := ((h1.sub h2).add h3).sub h4
  convert h using 1
  ring

private noncomputable def u8 (x : ℝ) : ℝ :=
  x / Real.sqrt (8 + x ^ 2)

private lemma u8_hasDerivAt (x : ℝ) :
    HasDerivAt u8 (8 / (Real.sqrt (8 + x ^ 2)) ^ 3) x := by
  unfold u8
  have hpos : 0 < 8 + x ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (8 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hx2 : HasDerivAt (fun y : ℝ => 8 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 8
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt (8 + y ^ 2))
      (x / Real.sqrt (8 + x ^ 2)) x := by
    have h := hx2.sqrt hpos.ne'
    convert h using 1
    field_simp [hsqrt_ne]
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h := hid.div hs hsqrt_ne
  convert h using 1
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma expr8 : (8 : ℝ) ^ ((9 : ℝ) / 2) = 8192 * Real.sqrt 2 := by
  rw [show (9 : ℝ) / 2 = (4 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
  norm_num
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [← Real.sqrt_eq_rpow, hsqrt8]
  ring

private lemma trial_eq (x : ℝ) :
    (35 / (64 * Real.sqrt 2)) * (1 + x ^ 2 / 8) ^ (-(9 : ℝ) / 2) =
      (35 / 32 : ℝ) * ((1 - (u8 x) ^ 2) ^ 3 * (8 / (Real.sqrt (8 + x ^ 2)) ^ 3)) := by
  unfold u8
  have hpos : 0 < 8 + x ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (8 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : Real.sqrt (8 + x ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : (Real.sqrt (8 + x ^ 2)) ^ 2 = 8 + x ^ 2 := Real.sq_sqrt hpos.le
  have hbase : 1 + x ^ 2 / 8 = ((Real.sqrt (8 + x ^ 2)) ^ 2) / 8 := by
    rw [hsqrt_sq]
    ring
  rw [hbase]
  have h1mu : 1 - (x / Real.sqrt (8 + x ^ 2)) ^ 2 =
      ((8 : ℝ) / (Real.sqrt (8 + x ^ 2)) ^ 2) := by
    rw [div_pow, hsqrt_sq]
    field_simp [hsqrt_ne]
    ring
  rw [h1mu]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_nonneg : 0 ≤ ((Real.sqrt (8 + x ^ 2)) ^ 2 : ℝ) := by positivity
  have hs9 : (((Real.sqrt (8 + x ^ 2)) ^ 2 : ℝ) ^ ((9 : ℝ) / 2)) =
      (Real.sqrt (8 + x ^ 2)) ^ 9 := by
    have hsq : (Real.sqrt (8 + x ^ 2)) ^ 2 = (Real.sqrt (8 + x ^ 2)) ^ (2 : ℝ) :=
      (Real.rpow_natCast (Real.sqrt (8 + x ^ 2)) 2).symm
    calc
      (((Real.sqrt (8 + x ^ 2)) ^ 2 : ℝ) ^ ((9 : ℝ) / 2))
          = ((Real.sqrt (8 + x ^ 2)) ^ (2 : ℝ)) ^ ((9 : ℝ) / 2) := by rw [hsq]
      _ = (Real.sqrt (8 + x ^ 2)) ^ ((2 : ℝ) * ((9 : ℝ) / 2)) :=
            (Real.rpow_mul hsqrt_pos.le (2 : ℝ) ((9 : ℝ) / 2)).symm
      _ = (Real.sqrt (8 + x ^ 2)) ^ (9 : ℝ) := by norm_num
      _ = (Real.sqrt (8 + x ^ 2)) ^ 9 := Real.rpow_natCast _ 9
  rw [show (-(9 : ℝ) / 2 : ℝ) = -((9 : ℝ) / 2) by norm_num]
  rw [Real.rpow_neg (by positivity) ((9 : ℝ) / 2)]
  rw [Real.div_rpow hs2_nonneg (by norm_num) ((9 : ℝ) / 2)]
  rw [inv_div, hs9, expr8]
  field_simp [hsqrt_ne, hsqrt2_ne]
  ring

private lemma tPDFReal8_eq (x : ℝ) :
    tPDFReal 8 x = (35 / (64 * Real.sqrt 2)) * (1 + x ^ 2 / 8) ^ (-(9 : ℝ) / 2) := by
  unfold tPDFReal
  simp only [show (0 : ℝ) < 8 by norm_num, ↓reduceIte]
  change (Real.Gamma ((8 + 1) / 2) / (Real.sqrt (8 * Real.pi) * Real.Gamma (8 / 2))) *
      (1 + x ^ 2 / 8) ^ (-(8 + 1) / 2 : ℝ) = _
  have hgamma9 : Real.Gamma (9 / 2) = 105 * Real.sqrt Real.pi / 16 := by
    have h := Real.Gamma_nat_add_half 4
    have h' : Real.Gamma (((4 : ℕ) : ℝ) + 1 / 2) = Real.Gamma (9 / 2) := by norm_num
    rw [← h', h]
    norm_num [Nat.doubleFactorial]
  have hgamma4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]
    norm_num
  have hsqrt : Real.sqrt ((8 : ℝ) * Real.pi) = Real.sqrt 8 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [show -((8 : ℝ) + 1) / 2 = -(9 : ℝ) / 2 by norm_num,
    show ((8 : ℝ) + 1) / 2 = 9 / 2 by norm_num,
    show (8 : ℝ) / 2 = 4 by norm_num,
    hgamma9, hgamma4, hsqrt, hsqrt8]
  field_simp [hpi_pos.ne', hsqrt2.ne']
  ring

private lemma t8PDF_nonneg (x : ℝ) : 0 ≤ tPDFReal 8 x := by
  rw [tPDFReal8_eq]
  positivity

private lemma t8PDF_continuous : Continuous (tPDFReal 8) := by
  have hfun : tPDFReal 8 =
      fun x : ℝ => (35 / (64 * Real.sqrt 2)) * (1 + x ^ 2 / 8) ^ (-(9 : ℝ) / 2) := by
    funext x
    exact tPDFReal8_eq x
  rw [hfun]
  have hbase : Continuous (fun x : ℝ => 1 + x ^ 2 / 8) := by fun_prop
  have hrpow : Continuous (fun x : ℝ => (1 + x ^ 2 / 8) ^ (-(9 : ℝ) / 2)) :=
    hbase.rpow_const (fun x => Or.inl (by positivity))
  exact continuous_const.mul hrpow

private lemma t8PDF_bound (x : ℝ) :
    ‖tPDFReal 8 x‖ ≤
      (35 / (64 * Real.sqrt 2)) * (8 : ℝ) ^ ((9 : ℝ) / 2) * (1 + x ^ 2) ^ (-(9 : ℝ) / 2) := by
  rw [tPDFReal8_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb1_pos : 0 < (1 + x ^ 2) / 8 := by positivity
  have hb1_le : (1 + x ^ 2) / 8 ≤ 1 + x ^ 2 / 8 := by nlinarith
  have hle : (1 + x ^ 2 / 8 : ℝ) ^ (-(9 : ℝ) / 2) ≤
      ((1 + x ^ 2) / 8) ^ (-(9 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hb1_pos hb1_le (by norm_num)
  have hdiv : ((1 + x ^ 2) / 8 : ℝ) ^ (-(9 : ℝ) / 2) =
      8 ^ ((9 : ℝ) / 2) * (1 + x ^ 2) ^ (-(9 : ℝ) / 2) := by
    have hnum : 0 ≤ 1 + x ^ 2 := by positivity
    rw [Real.div_rpow hnum (by norm_num) (-(9 : ℝ) / 2),
      show (-(9 : ℝ) / 2 : ℝ) = -(9 / 2) by norm_num,
      Real.rpow_neg (show (0 : ℝ) ≤ 8 by norm_num) ((9 : ℝ) / 2),
      Real.rpow_neg hnum ((9 : ℝ) / 2)]
    field_simp
  calc
    (35 / (64 * Real.sqrt 2) : ℝ) * (1 + x ^ 2 / 8) ^ (-(9 : ℝ) / 2)
        ≤ (35 / (64 * Real.sqrt 2)) * ((1 + x ^ 2) / 8) ^ (-(9 : ℝ) / 2) := by gcongr
    _ = (35 / (64 * Real.sqrt 2)) *
          (8 ^ ((9 : ℝ) / 2) * (1 + x ^ 2) ^ (-(9 : ℝ) / 2)) := by rw [hdiv]
    _ = (35 / (64 * Real.sqrt 2)) * (8 : ℝ) ^ ((9 : ℝ) / 2) *
          (1 + x ^ 2) ^ (-(9 : ℝ) / 2) := by ring

private lemma t8PDF_integrable : Integrable (tPDFReal 8) (volume : Measure ℝ) := by
  have hbase : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(9 : ℝ) / 2))
      (volume : Measure ℝ) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := (volume : Measure ℝ))
      (r := 9) (by norm_num)
    convert h using 1
    norm_num
  have hC := hbase.const_mul ((35 / (64 * Real.sqrt 2)) * (8 : ℝ) ^ ((9 : ℝ) / 2))
  refine hC.mono' t8PDF_continuous.aestronglyMeasurable ?_
  filter_upwards with x
  simpa using t8PDF_bound x

private lemma u8_top : Tendsto u8 atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hinvpow : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have h8 : Tendsto (fun x : ℝ => 8 * (x ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hinvpow
  have hbase : Tendsto (fun x : ℝ => 8 * (x ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using h8.add tendsto_const_nhds
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (8 * (x ^ 2)⁻¹ + 1)) atTop (𝓝 1) := by
    have h0 := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hbase
    simpa only [Function.comp_def, Real.sqrt_one] using h0
  have hinv : Tendsto (fun x : ℝ => (Real.sqrt (8 * (x ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
    simpa using hsqrt.inv₀ (by norm_num)
  refine Tendsto.congr' ?_ hinv
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  unfold u8
  have hs : 0 < Real.sqrt (8 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < Real.sqrt (8 * (x ^ 2)⁻¹ + 1) := Real.sqrt_pos.mpr (by positivity)
  apply (sq_eq_sq₀ (inv_pos.mpr hr).le (div_pos hx hs).le).mp
  rw [div_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  field_simp [hx2ne]

private lemma u8_bot : Tendsto u8 atBot (𝓝 (-1)) := by
  have hcomp : Tendsto (fun x : ℝ => u8 (-x)) atBot (𝓝 1) :=
    u8_top.comp tendsto_neg_atBot_atTop
  have hodd : (fun x : ℝ => u8 (-x)) = fun x => -u8 x := by
    funext x
    unfold u8
    simp only [neg_sq, neg_div]
  rw [hodd] at hcomp
  simpa using hcomp.neg

private noncomputable def Ft8 (x : ℝ) : ℝ :=
  (1 : ℝ) / 2 + (35 / 32 : ℝ) * P3 (u8 x)

private lemma Ft8_hasDerivAt (x : ℝ) : HasDerivAt Ft8 (tPDFReal 8 x) x := by
  unfold Ft8
  have hp := (P3_hasDerivAt (u8 x)).comp x (u8_hasDerivAt x)
  have h := (hp.const_mul (35 / 32 : ℝ)).const_add (1 / 2 : ℝ)
  convert h using 1
  · rfl
  · rw [tPDFReal8_eq]
    exact trial_eq x

private lemma Ft8_top : Tendsto Ft8 atTop (𝓝 1) := by
  have hcomp : Tendsto (fun x => P3 (u8 x)) atTop (𝓝 (P3 1)) :=
    (P3_continuous.tendsto (1 : ℝ)).comp u8_top
  rw [show P3 1 = (16 : ℝ) / 35 by unfold P3; norm_num] at hcomp
  unfold Ft8
  have h := (hcomp.const_mul (35 / 32 : ℝ)).const_add ((1 : ℝ) / 2)
  convert h using 1
  norm_num

private lemma Ft8_bot : Tendsto Ft8 atBot (𝓝 0) := by
  have hcomp : Tendsto (fun x => P3 (u8 x)) atBot (𝓝 (P3 (-1))) :=
    (P3_continuous.tendsto (-1 : ℝ)).comp u8_bot
  rw [show P3 (-1) = -(16 : ℝ) / 35 by unfold P3; norm_num] at hcomp
  unfold Ft8
  have h := (hcomp.const_mul (35 / 32 : ℝ)).const_add ((1 : ℝ) / 2)
  convert h using 1
  norm_num

private lemma integral_t8PDF : ∫ x : ℝ, tPDFReal 8 x = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (f := Ft8) (f' := tPDFReal 8)
    (m := 0) (n := 1) Ft8_hasDerivAt t8PDF_integrable Ft8_bot Ft8_top
  simpa using h

private lemma t8_isProbabilityMeasure : IsProbabilityMeasure (tMeasure 8) := by
  constructor
  unfold tMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] tPDFReal 8 := ae_of_all _ t8PDF_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal t8PDF_integrable hnn, integral_t8PDF]
  simp

private lemma cdf_t8_eq (x : ℝ) : cdf (tMeasure 8) x = Ft8 x := by
  have : IsProbabilityMeasure (tMeasure 8) := t8_isProbabilityMeasure
  rw [cdf_eq_real]
  unfold tMeasure
  rw [withDensity_real_apply_eq_integral
    (μ := (volume : Measure ℝ))
    (f := fun y : ℝ => ENNReal.ofReal (tPDFReal 8 y))
    (s := Set.Iic x)
    t8PDF_continuous.measurable.ennreal_ofReal.aemeasurable
    (by filter_upwards with y _; exact ENNReal.ofReal_lt_top)
    measurableSet_Iic.nullMeasurableSet]
  rw [show (∫ y in Set.Iic x, (ENNReal.ofReal (tPDFReal 8 y)).toReal ∂(volume : Measure ℝ)) =
      ∫ y in Set.Iic x, tPDFReal 8 y ∂(volume : Measure ℝ) from by
    apply setIntegral_congr_fun measurableSet_Iic
    intro y _
    exact ENNReal.toReal_ofReal (t8PDF_nonneg y)]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (f := Ft8) (f' := tPDFReal 8)
    (a := x) (m := 0) (fun y _ => Ft8_hasDerivAt y) t8PDF_integrable.integrableOn Ft8_bot
  rw [hftc]
  simp

private lemma Ft8_neg (x : ℝ) : Ft8 (-x) = 1 - Ft8 x := by
  unfold Ft8 P3 u8
  simp only [neg_sq, neg_div]
  ring

private lemma t8_cdf_continuous : Continuous (cdf (tMeasure 8)) := by
  have hfun : cdf (tMeasure 8) = Ft8 := funext cdf_t8_eq
  rw [hfun]
  unfold Ft8
  have hu8_cont : Continuous u8 :=
    continuous_iff_continuousAt.mpr fun x => (u8_hasDerivAt x).continuousAt
  exact continuous_const.add (continuous_const.mul (P3_continuous.comp hu8_cont))

private lemma isQuantile_sInf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdf μ (sInf {x : ℝ | p ≤ cdf μ x}) = p := by
  let A : Set ℝ := {x : ℝ | p ≤ cdf μ x}
  have hne : A.Nonempty := by
    have ht := (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp1)
    rw [eventually_atTop] at ht
    obtain ⟨M, hM⟩ := ht
    exact ⟨M, (hM M le_rfl).le⟩
  have hbdd : BddBelow A := by
    have hb := (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp0)
    rw [eventually_atBot] at hb
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    intro x hx
    by_contra hxlt
    have hxM : x < M := lt_of_not_ge hxlt
    have hle : cdf μ x ≤ cdf μ M := monotone_cdf μ hxM.le
    have hMx : cdf μ M < p := hM M le_rfl
    linarith [show p ≤ cdf μ x from hx]
  let q := sInf A
  have hge : ∀ x : ℝ, q < x → p ≤ cdf μ x := by
    intro x hx
    obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact le_trans hyA (monotone_cdf μ hyx.le)
  have hqcont : ContinuousAt (cdf μ) q := hcont.continuousAt
  have h1 : p ≤ cdf μ q := by
    have htw : Tendsto (cdf μ) (𝓝[>] q) (𝓝 (cdf μ q)) :=
      hqcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in 𝓝[>] q, p ≤ cdf μ x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hge x hx
    exact ge_of_tendsto htw hev
  have h2 : cdf μ q ≤ p := by
    by_contra hlt
    have hp_lt : p < cdf μ q := lt_of_not_ge hlt
    have hnear : ∀ᶠ x in 𝓝 q, p < cdf μ x :=
      hqcont.eventually (Ioi_mem_nhds hp_lt)
    rw [Metric.eventually_nhds_iff] at hnear
    obtain ⟨ε, hε, hball⟩ := hnear
    let y := q - ε / 2
    have hyball : y ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Real.dist_eq,
        show y - q = -(ε / 2) by dsimp [y]; ring,
        abs_neg, abs_of_nonneg (by linarith)]
      linarith
    have hle : q ≤ y := csInf_le hbdd (le_of_lt (hball hyball))
    dsimp [y] at hle
    linarith
  exact le_antisymm h2 h1

private lemma Ft8_sub_half_sq (x : ℝ) :
    (Ft8 x - 1 / 2) ^ 2 =
      ((35 / 32 : ℝ) ^ 2) * (x ^ 2 / (8 + x ^ 2)) *
        (1 - x ^ 2 / (8 + x ^ 2) + (3 / 5 : ℝ) * (x ^ 2 / (8 + x ^ 2)) ^ 2 -
          (1 / 7 : ℝ) * (x ^ 2 / (8 + x ^ 2)) ^ 3) ^ 2 := by
  have hu2 : (u8 x) ^ 2 = x ^ 2 / (8 + x ^ 2) := by
    unfold u8
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hP3 : P3 (u8 x) = u8 x * (1 - (u8 x) ^ 2 + (3 / 5 : ℝ) * ((u8 x) ^ 2) ^ 2 -
      (1 / 7 : ℝ) * ((u8 x) ^ 2) ^ 3) := by
    unfold P3
    ring
  have hsub : Ft8 x - 1 / 2 = (35 / 32 : ℝ) * P3 (u8 x) := by
    unfold Ft8
    ring
  rw [hsub, hP3, mul_pow, mul_pow, hu2]
  ring

private lemma Ft8_sub_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ft8 x - 1 / 2 := by
  have hu_nn : 0 ≤ u8 x := by
    unfold u8
    positivity
  have hu2_le : (u8 x) ^ 2 ≤ 1 := by
    unfold u8
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
    linarith
  have hpoly : 0 ≤ 1 - (u8 x) ^ 2 + (3 / 5 : ℝ) * (u8 x) ^ 4 - (1 / 7 : ℝ) * (u8 x) ^ 6 := by
    have h1 : 0 ≤ 1 - (u8 x) ^ 2 := sub_nonneg.mpr hu2_le
    have h2 : 0 ≤ (u8 x) ^ 4 * ((3 / 5 : ℝ) - (1 / 7 : ℝ) * (u8 x) ^ 2) := by
      have h3 : (1 / 7 : ℝ) * (u8 x) ^ 2 ≤ 3 / 5 := by linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h3)
    linarith [show (3 / 5 : ℝ) * (u8 x) ^ 4 - (1 / 7 : ℝ) * (u8 x) ^ 6 =
      (u8 x) ^ 4 * ((3 / 5 : ℝ) - (1 / 7 : ℝ) * (u8 x) ^ 2) by ring]
  have hP3 : P3 (u8 x) =
      u8 x * (1 - (u8 x) ^ 2 + (3 / 5 : ℝ) * (u8 x) ^ 4 - (1 / 7 : ℝ) * (u8 x) ^ 6) := by
    unfold P3
    ring
  have hsub : Ft8 x - 1 / 2 = (35 / 32 : ℝ) * P3 (u8 x) := by
    unfold Ft8
    ring
  rw [hsub, hP3]
  exact mul_nonneg (by norm_num) (mul_nonneg hu_nn hpoly)

private lemma cdf_t8_2306_lt : cdf (tMeasure 8) ((2306 : ℝ) / 1000) < 39 / 40 := by
  rw [cdf_t8_eq]
  have hsq : (Ft8 ((2306 : ℝ) / 1000) - 1 / 2) ^ 2 < ((19 : ℝ) / 40) ^ 2 := by
    rw [Ft8_sub_half_sq]
    norm_num
  have hnn : 0 ≤ Ft8 ((2306 : ℝ) / 1000) - 1 / 2 := Ft8_sub_half_nonneg (by norm_num)
  nlinarith

private lemma cdf_t8_2307_gt : (39 : ℝ) / 40 < cdf (tMeasure 8) ((2307 : ℝ) / 1000) := by
  rw [cdf_t8_eq]
  have hsq : ((19 : ℝ) / 40) ^ 2 < (Ft8 ((2307 : ℝ) / 1000) - 1 / 2) ^ 2 := by
    rw [Ft8_sub_half_sq]
    norm_num
  have hnn : 0 ≤ Ft8 ((2307 : ℝ) / 1000) - 1 / 2 := Ft8_sub_half_nonneg (by norm_num)
  nlinarith

private lemma mem_tInterval_generic (μ q xbar s2 : ℝ) (hs2 : 0 < s2) :
    μ ∈ Set.Icc (xbar - q * Real.sqrt s2 / Real.sqrt 9)
        (xbar + q * Real.sqrt s2 / Real.sqrt 9) ↔
      -q ≤ (xbar - μ) / (Real.sqrt s2 / Real.sqrt 9) ∧
        (xbar - μ) / (Real.sqrt s2 / Real.sqrt 9) ≤ q := by
  have hdpos : 0 < Real.sqrt s2 / Real.sqrt 9 :=
    div_pos (Real.sqrt_pos.mpr hs2) (Real.sqrt_pos.mpr (by norm_num))
  have hleft : xbar - q * Real.sqrt s2 / Real.sqrt 9 =
      xbar - q * (Real.sqrt s2 / Real.sqrt 9) := by ring
  have hright : xbar + q * Real.sqrt s2 / Real.sqrt 9 =
      xbar + q * (Real.sqrt s2 / Real.sqrt 9) := by ring
  rw [hleft, hright, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(le_div_iff₀ hdpos).mpr (by linarith), (div_le_iff₀ hdpos).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h1' := (le_div_iff₀ hdpos).mp h1
    have h2' := (div_le_iff₀ hdpos).mp h2
    exact ⟨by linarith, by linarith⟩

private lemma quantile_Icc_prob (q : ℝ) (hT : T8QuantileModel q) :
    (tMeasure 8).real (Set.Icc (-q) q) = 19 / 20 := by
  have : IsProbabilityMeasure (tMeasure 8) := t8_isProbabilityMeasure
  have hq : cdf (tMeasure 8) q = 39 / 40 := hT
  have hnq : cdf (tMeasure 8) (-q) = 1 / 40 := by
    rw [cdf_t8_eq, Ft8_neg, ← cdf_t8_eq, hq]
    norm_num
  have hqpos : 0 < q := by
    by_contra h
    have hle : q ≤ -q := by linarith
    have hm := (cdf (tMeasure 8)).mono hle
    rw [hq, hnq] at hm
    norm_num at hm
  have hmeas : (tMeasure 8).real (Set.Iic q) = 39 / 40 := by
    rw [← cdf_eq_real (tMeasure 8) q]
    exact hq
  have hmeasn : (tMeasure 8).real (Set.Iic (-q)) = 1 / 40 := by
    rw [← cdf_eq_real (tMeasure 8) (-q)]
    exact hnq
  have : NullSingletonClass (tMeasure 8) := by
    unfold tMeasure
    infer_instance
  have hIio : (tMeasure 8).real (Set.Iio (-q)) = 1 / 40 := by
    rw [measureReal_congr (MeasureTheory.Iio_ae_eq_Iic (μ := tMeasure 8) (a := -q))]
    exact hmeasn
  have hsubset : Set.Iio (-q) ⊆ Set.Iic q := fun x hx => by
    simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢
    linarith
  have hseteq : Set.Icc (-q) q = Set.Iic q \ Set.Iio (-q) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1⟩
  rw [hseteq, measureReal_sdiff hsubset measurableSet_Iio, hmeas, hIio]
  norm_num

private lemma tInterval_eq_760 (q : ℝ) :
    tInterval9 q 760 64 = Set.Icc (760 - 8 * q / 3 : ℝ) (760 + 8 * q / 3 : ℝ) := by
  have h64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold tInterval9
  rw [h64, h9]
  congr 1 <;> ring

theorem p3_6_1 : p3_6_1_stmt := by
  have : IsProbabilityMeasure (tMeasure 8) := t8_isProbabilityMeasure
  refine ⟨t8_isProbabilityMeasure, ?_, ?_⟩
  · refine ⟨sInf {x : ℝ | (39 : ℝ) / 40 ≤ cdf (tMeasure 8) x}, ?_⟩
    exact isQuantile_sInf (tMeasure 8) t8_cdf_continuous (by norm_num) (by norm_num)
  · intro μ v hv q hqT
    have hlaw : HasLaw (pivot9 μ) (tMeasure 8) (normalSampleMeasure9 μ v) := by
      refine ⟨by unfold pivot9 sampleVarN sampleMeanN; fun_prop, ?_⟩
      have h := awesome_exams.ma212.sampling.meanPivot_hasLaw_t 8 (by norm_num) μ v hv
      have hp : pivot9 μ = fun x : Fin 9 → ℝ =>
          (sampling.sampleMean 9 x - μ) /
            (Real.sqrt (sampling.sampleVar 9 x) / Real.sqrt ((8 : ℝ) + 1)) := by
        ext x
        have hm : sampleMeanN 9 x = sampling.sampleMean 9 x := rfl
        have hvv : sampleVarN 9 x = sampling.sampleVar 9 x := by
          unfold sampleVarN sampling.sampleVar; rw [hm]
        unfold pivot9
        rw [hm, hvv]
        norm_num
      have htm : sampling.tMeasure (8 : ℝ) = tMeasure 8 := rfl
      rw [normalSampleMeasure9, hp, ← htm]
      simpa only [Nat.cast_ofNat, show (8 : ℕ) + 1 = 9 by rfl] using h
    have hae : ∀ᵐ x ∂(normalSampleMeasure9 μ v), 0 < sampleVarN 9 x :=
      awesome_exams.ma212.sampling.ae_sampleVar_pos 8 (by norm_num) μ v hv
    have hq_gt : (2306 : ℝ) / 1000 < q := by
      by_contra hle
      have hm := monotone_cdf (tMeasure 8) (le_of_not_gt hle)
      rw [hqT] at hm
      linarith [cdf_t8_2306_lt]
    have hq_lt : q < (2307 : ℝ) / 1000 := by
      by_contra hle
      have hm := monotone_cdf (tMeasure 8) (le_of_not_gt hle)
      rw [hqT] at hm
      linarith [cdf_t8_2307_gt]
    refine ⟨?_, tInterval_eq_760 q, ⟨hq_gt, hq_lt⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hae_set : {x : Fin 9 → ℝ |
          μ ∈ tInterval9 q (sampleMeanN 9 x) (sampleVarN 9 x)}
        =ᵐ[normalSampleMeasure9 μ v] {x : Fin 9 → ℝ |
          pivot9 μ x ∈ Set.Icc (-q) q} := by
      filter_upwards [hae] with x hx
      have h := mem_tInterval_generic μ q (sampleMeanN 9 x) (sampleVarN 9 x) hx
      simpa [tInterval9, pivot9, Set.mem_Icc] using h
    rw [measureReal_congr hae_set]
    have hmeas := hlaw.measureReal_eq
      (p := fun t : ℝ => -q ≤ t ∧ t ≤ q)
      (by
        show MeasurableSet {x : ℝ | -q ≤ x ∧ x ≤ q}
        exact measurableSet_Icc)
    change (normalSampleMeasure9 μ v).real
      {x : Fin 9 → ℝ | -q ≤ pivot9 μ x ∧ pivot9 μ x ≤ q} = 19 / 20
    rw [hmeas]
    exact quantile_Icc_prob q hqT

/-! ### Part 2: Exact sampling law of $Z$, quantile existence, Type I error, and $q < 2$ -/

private lemma continuous_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have hleft_eq : Function.leftLim (cdf μ) x = cdf μ x := by
    have hsingle : (cdf μ).measure {x} = 0 := by
      rw [measure_cdf μ]
      exact measure_singleton x
    rw [StieltjesFunction.measure_singleton] at hsingle
    have hle : Function.leftLim (cdf μ) x ≤ cdf μ x := (monotone_cdf μ).leftLim_le le_rfl
    have hzero : cdf μ x - Function.leftLim (cdf μ) x = 0 := by
      by_contra hne
      have hpos : 0 < cdf μ x - Function.leftLim (cdf μ) x :=
        lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hne)
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hsingle
    linarith
  rw [hleft_eq]

private lemma gaussian01_nullSingleton : NullSingletonClass (gaussianReal 0 1) := by
  refine ⟨fun x => ?_⟩
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact (withDensity_absolutelyContinuous _ _) Real.volume_singleton

private lemma gaussian01_cdf_continuous : Continuous (cdf (gaussianReal 0 1)) := by
  have : NullSingletonClass (gaussianReal 0 1) := gaussian01_nullSingleton
  exact continuous_cdf_of_nullSingletonClass (gaussianReal 0 1)

private lemma gaussian01_map_neg :
    (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb (gaussianPDF 0 1) s]
  refine setLIntegral_congr_fun (measurable_neg hs) (fun x _ => ?_)
  simp [gaussianPDF, gaussianPDFReal]

private lemma gaussian01_real_Iio_neg (a : ℝ) :
    (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  calc
    (gaussianReal 0 1).real (Set.Iio (-a))
        = (gaussianReal 0 1).real ((fun x : ℝ => -x) ⁻¹' Set.Ioi a) := by rw [hpre]
    _ = ((gaussianReal 0 1).map (fun x : ℝ => -x)).real (Set.Ioi a) :=
          (MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Ioi).symm
    _ = (gaussianReal 0 1).real (Set.Ioi a) := by rw [gaussian01_map_neg]

private lemma gaussian01_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := gaussian01_nullSingleton
  rw [cdf_eq_real]
  have htot := measureReal_add_measureReal_compl
    (μ := gaussianReal 0 1) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at htot
  have hio : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) :=
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hsym : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
    simpa using gaussian01_real_Iio_neg 0
  linarith

private lemma gaussian01_twoSided_tail (q : ℝ) (hq : TwoSidedZTest36 q) :
    (gaussianReal 0 1).real {u : ℝ | q < |u|} = alpha36 := by
  have hq39 : cdf (gaussianReal 0 1) q = 39 / 40 := by
    unfold TwoSidedZTest36 IsQuantile alpha36 at hq
    linarith
  have hqpos : 0 < q := by
    by_contra hle
    have hm := monotone_cdf (gaussianReal 0 1) (le_of_not_gt hle)
    rw [hq39, gaussian01_cdf_zero] at hm
    norm_num at hm
  have hIic : (gaussianReal 0 1).real (Set.Iic q) = 39 / 40 := by
    rw [← cdf_eq_real]
    exact hq39
  have hIoi : (gaussianReal 0 1).real (Set.Ioi q) = 1 / 40 := by
    have htot := measureReal_add_measureReal_compl
      (μ := gaussianReal 0 1) (s := Set.Iic q) measurableSet_Iic
    rw [Set.compl_Iic, probReal_univ, hIic] at htot
    linarith
  have hIio : (gaussianReal 0 1).real (Set.Iio (-q)) = 1 / 40 := by
    rw [gaussian01_real_Iio_neg, hIoi]
  have hset : {u : ℝ | q < |u|} = Set.Iio (-q) ∪ Set.Ioi q := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-q)) (Set.Ioi q) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith
  rw [hset, measureReal_union hdisj measurableSet_Ioi, hIio, hIoi]
  unfold alpha36
  norm_num

private noncomputable def tailDom (t : ℝ) : ℝ :=
  -((2 * t) / (2 * t ^ 2 + 1)) * Real.exp (-(t ^ 2) / 2)

private noncomputable def tailDomDeriv (t : ℝ) : ℝ :=
  ((4 * t ^ 4 + 6 * t ^ 2 - 2) / (2 * t ^ 2 + 1) ^ 2) * Real.exp (-(t ^ 2) / 2)

private lemma tailDom_hasDerivAt (t : ℝ) :
    HasDerivAt tailDom (tailDomDeriv t) t := by
  unfold tailDom tailDomDeriv
  have hden : (2 * t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hden_d : HasDerivAt (fun x : ℝ => 2 * x ^ 2 + 1) (4 * t) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).add_const (1 : ℝ)
    convert h using 1
    ring
  have hrat : HasDerivAt (fun x : ℝ => -((2 * x) / (2 * x ^ 2 + 1)))
      (-((2 * (2 * t ^ 2 + 1) - 2 * t * (4 * t)) / (2 * t ^ 2 + 1) ^ 2)) t :=
    (hnum.div hden_d hden).neg
  have hexp_arg : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
    have h := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
    convert h using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
      (Real.exp (-(t ^ 2) / 2) * (-t)) t :=
    hexp_arg.exp
  have hmul := hrat.mul hexp
  convert hmul using 1
  field_simp [hden]
  ring

private lemma exp_le_tailDomDeriv {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (-(t ^ 2) / 2) ≤ tailDomDeriv t := by
  unfold tailDomDeriv
  have hden : 0 < (2 * t ^ 2 + 1) ^ 2 := by positivity
  have hrat : (1 : ℝ) ≤ (4 * t ^ 4 + 6 * t ^ 2 - 2) / (2 * t ^ 2 + 1) ^ 2 := by
    rw [one_le_div hden]
    nlinarith
  have hexp : 0 ≤ Real.exp (-(t ^ 2) / 2) := (Real.exp_pos _).le
  simpa using mul_le_mul_of_nonneg_right hrat hexp

private lemma gaussianPDFReal01_eq (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
  unfold gaussianPDFReal
  simp [sub_zero, mul_one]

private lemma gaussian01_Ioi_two_lt :
    (gaussianReal 0 1).real (Set.Ioi (2 : ℝ)) < 1 / 40 := by
  have hreal_eq : (gaussianReal 0 1).real (Set.Ioi (2 : ℝ)) =
      ∫ t in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 t := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [withDensity_real_apply_eq_integral
      (μ := (volume : Measure ℝ))
      (f := gaussianPDF 0 1)
      (s := Set.Ioi (2 : ℝ))
      (measurable_gaussianPDF 0 1).aemeasurable
      (by
        filter_upwards with x _
        exact ENNReal.ofReal_lt_top)
      measurableSet_Ioi.nullMeasurableSet]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    exact ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)
  rw [hreal_eq]
  have hbound_b : ∀ b : ℝ, 2 ≤ b →
      ∫ t in (2 : ℝ)..b, gaussianPDFReal 0 1 t ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ((4 : ℝ) / 9 * Real.exp (-2)) := by
    intro b hb
    have hfactor : (∫ t in (2 : ℝ)..b, gaussianPDFReal 0 1 t) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (2 : ℝ)..b, Real.exp (-(t ^ 2) / 2) := by
      simp_rw [gaussianPDFReal01_eq]
      exact intervalIntegral.integral_const_mul _ _
    rw [hfactor]
    have hmono : (∫ t in (2 : ℝ)..b, Real.exp (-(t ^ 2) / 2)) ≤
        ∫ t in (2 : ℝ)..b, tailDomDeriv t := by
      apply intervalIntegral.integral_mono_on hb
      · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2) / 2)).intervalIntegrable 2 b
      · have hcont : Continuous tailDomDeriv := by
          unfold tailDomDeriv
          refine Continuous.mul ?_ (by fun_prop)
          exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
        exact hcont.intervalIntegrable 2 b
      · intro t ht
        exact exp_le_tailDomDeriv ht.1
    have hftc : (∫ t in (2 : ℝ)..b, tailDomDeriv t) = tailDom b - tailDom 2 := by
      have hcont : Continuous tailDomDeriv := by
        unfold tailDomDeriv
        refine Continuous.mul ?_ (by fun_prop)
        exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => tailDom_hasDerivAt t) (hcont.intervalIntegrable 2 b)
    have htb_nonpos : tailDom b ≤ 0 := by
      unfold tailDom
      have h1 : 0 ≤ (2 * b) / (2 * b ^ 2 + 1) := by positivity
      have h2 : 0 ≤ Real.exp (-(b ^ 2) / 2) := (Real.exp_pos _).le
      nlinarith
    have ht2 : tailDom 2 = -((4 : ℝ) / 9) * Real.exp (-2) := by
      unfold tailDom
      norm_num
    have hint_le : (∫ t in (2 : ℝ)..b, Real.exp (-(t ^ 2) / 2)) ≤
        (4 : ℝ) / 9 * Real.exp (-2) := by
      linarith
    have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left hint_le hinv_nn
  have htend := intervalIntegral_tendsto_integral_Ioi (a := (2 : ℝ))
    (integrable_gaussianPDFReal 0 1).integrableOn tendsto_id
  have hint_le : (∫ t in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ((4 : ℝ) / 9 * Real.exp (-2)) := by
    apply le_of_tendsto htend
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with b hb
    exact hbound_b b hb
  have hnum : (Real.sqrt (2 * Real.pi))⁻¹ * ((4 : ℝ) / 9 * Real.exp (-2)) < 1 / 40 := by
    have he2 : (109 : ℝ) / 15 ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact h
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq_lt : ((160 : ℝ) / 9) ^ 2 < 2 * Real.pi * (Real.exp 2) ^ 2 := by
      have h1 : ((109 : ℝ) / 15) ^ 2 ≤ (Real.exp 2) ^ 2 := by nlinarith
      have h2 : (6 : ℝ) * ((109 : ℝ) / 15) ^ 2 < 2 * Real.pi * (Real.exp 2) ^ 2 := by
        nlinarith
      have h3 : ((160 : ℝ) / 9) ^ 2 < (6 : ℝ) * ((109 : ℝ) / 15) ^ 2 := by norm_num
      linarith
    have hprod_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp 2 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos 2)
    have hprod_sq : (Real.sqrt (2 * Real.pi) * Real.exp 2) ^ 2 =
        2 * Real.pi * (Real.exp 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hgt : (160 : ℝ) / 9 < Real.sqrt (2 * Real.pi) * Real.exp 2 := by
      nlinarith
    rw [Real.exp_neg]
    have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * ((4 : ℝ) / 9 * (Real.exp 2)⁻¹) =
        ((4 : ℝ) / 9) / (Real.sqrt (2 * Real.pi) * Real.exp 2) := by
      field_simp [hprod_pos.ne']
    rw [hrew, div_lt_iff₀ hprod_pos]
    linarith
  exact lt_of_le_of_lt hint_le hnum

private lemma gaussian01_cdf_two_gt : (39 : ℝ) / 40 < cdf (gaussianReal 0 1) 2 := by
  rw [cdf_eq_real]
  have htot := measureReal_add_measureReal_compl
    (μ := gaussianReal 0 1) (s := Set.Iic (2 : ℝ)) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at htot
  linarith [gaussian01_Ioi_two_lt]

private lemma zStatSample36_hasLaw {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 4 → Ω → ℝ) (μ : ℝ)
    (hsample : IsNormalSample4 μ P X) (hH0 : μ ∈ H0_36) :
    HasLaw (zStatSample36 10 X) (gaussianReal 0 1) P := by
  rcases hsample with ⟨hind, hX⟩
  have hμ : μ = 10 := hH0
  subst hμ
  have h01_ind : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  have h01 : HasLaw (X 0 + X 1) (gaussianReal 20 8) P := by
    have h := h01_ind.hasLaw_add (hX 0) (hX 1)
    rw [gaussianReal_conv_gaussianReal] at h
    convert h using 2 <;> norm_num
  have h012_ind : IndepFun (X 0 + X 1) (X 2) P := by
    have h := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).aemeasurable)
      (s := ({0, 1} : Finset (Fin 4))) (i := 2) (by decide)
    convert h using 1
    ext ω
    simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  have h012 : HasLaw ((X 0 + X 1) + X 2) (gaussianReal 30 12) P := by
    have h := h012_ind.hasLaw_add h01 (hX 2)
    rw [gaussianReal_conv_gaussianReal] at h
    convert h using 2 <;> norm_num
  have h0123_ind : IndepFun ((X 0 + X 1) + X 2) (X 3) P := by
    have h := hind.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).aemeasurable)
      (s := ({0, 1, 2} : Finset (Fin 4))) (i := 3) (by decide)
    convert h using 1
    ext ω
    simp [Finset.sum_insert, add_assoc]
  have hsum : HasLaw (fun ω => ∑ i : Fin 4, X i ω) (gaussianReal 40 16) P := by
    have h := h0123_ind.hasLaw_add h012 (hX 3)
    rw [gaussianReal_conv_gaussianReal] at h
    have hfun : ((X 0 + X 1) + X 2) + X 3 = fun ω => ∑ i : Fin 4, X i ω := by
      ext ω
      simp [Fin.sum_univ_four, add_assoc]
    rw [hfun] at h
    convert h using 2 <;> norm_num
  have hmean : HasLaw (sampleMean4 X) (gaussianReal 10 1) P := by
    have hmean_eq : sampleMean4 X = fun ω => (∑ i : Fin 4, X i ω) / 4 := by
      ext ω
      simp [sampleMean4, sampleMeanN]
    rw [hmean_eq]
    have h := gaussianReal_div_const hsum 4
    convert h using 2
    · norm_num
    · apply NNReal.eq
      push_cast
      norm_num
  have hsub : HasLaw (fun ω => sampleMean4 X ω - 10) (gaussianReal 0 1) P := by
    have h := gaussianReal_sub_const hmean 10
    convert h using 2
    norm_num
  convert hsub using 1
  ext ω
  unfold zStatSample36 sigma36
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  norm_num

theorem p3_6_2 : p3_6_2_stmt := by
  have hmean : sampleMeanN 4 data36 = 8 := by
    simp [sampleMeanN, data36, Fin.sum_univ_four]
    norm_num
  have hz : zStat36 10 = -2 := by
    simp [zStat36, sampleMean36, hmean, sigma36]
    norm_num
  have hquant_eq : ∀ q : ℝ, TwoSidedZTest36 q →
      gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39 / 40) := by
    intro q hq
    have hq39 : cdf (gaussianReal 0 1) q = 39 / 40 := by
      unfold TwoSidedZTest36 IsQuantile alpha36 at hq
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic q)),
      ← Measure.real_def, ← cdf_eq_real, hq39]
  refine ⟨hmean, hz, ?_, ?_⟩
  · let q0 := sInf {x : ℝ | (1 - alpha36 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) x}
    have hq0 : TwoSidedZTest36 q0 :=
      isQuantile_sInf (gaussianReal 0 1) gaussian01_cdf_continuous
        (by unfold alpha36; norm_num) (by unfold alpha36; norm_num)
    exact ⟨q0, hq0, hquant_eq q0 hq0⟩
  · intro q hq
    have hq39 : cdf (gaussianReal 0 1) q = 39 / 40 := by
      unfold TwoSidedZTest36 IsQuantile alpha36 at hq
      linarith
    have hq_lt2 : q < 2 := by
      by_contra hle
      have hm := monotone_cdf (gaussianReal 0 1) (le_of_not_gt hle)
      rw [hq39] at hm
      linarith [gaussian01_cdf_two_gt]
    have hrej : rejectH0_36 q := by
      unfold rejectH0_36
      rw [hz, abs_neg]
      norm_num
      exact hq_lt2
    refine ⟨hquant_eq q hq, hq_lt2, hrej, ?_⟩
    intro Ω _ P _ X μ hsample hH0
    have hlaw := zStatSample36_hasLaw P X μ hsample hH0
    refine ⟨hlaw, ?_⟩
    have hmeas_set : MeasurableSet {u : ℝ | q < |u|} := by
      have hset : {u : ℝ | q < |u|} = Set.Iio (-q) ∪ Set.Ioi q := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by linarith)
        · rintro (h | h)
          · exact Or.inr (by linarith)
          · exact Or.inl h
      rw [hset]
      exact measurableSet_Iio.union measurableSet_Ioi
    have hprob := hlaw.measureReal_eq (p := fun u : ℝ => q < |u|) hmeas_set
    change P.real {ω : Ω | q < |zStatSample36 10 X ω|} = alpha36
    rw [hprob]
    exact gaussian01_twoSided_tail q hq

theorem p3_6 : p3_6_stmt := ⟨p3_6_1, p3_6_2⟩

end

end awesome_exams.ma212.final.y2022_spring.p3_6
