module

public import awesome_exams.ma212.final.y2021_fall.p3_5.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2021_fall.p3_5

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

public section

noncomputable def P3 (u : ℝ) : ℝ := u - u^3 + (3/5:ℝ)*u^5 - (1/7:ℝ)*u^7

private lemma P3_hasDerivAt (u : ℝ) : HasDerivAt P3 ((1 - u^2)^3) u := by
  unfold P3
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => x^3) (3*u^2) u := by
    simpa using (hasDerivAt_pow 3 u)
  have h3 : HasDerivAt (fun x : ℝ => (3/5:ℝ)*x^5) ((3/5:ℝ)*(5*u^4)) u := by
    have := (hasDerivAt_pow 5 u).const_mul (3/5:ℝ)
    simpa using this
  have h4 : HasDerivAt (fun x : ℝ => (1/7:ℝ)*x^7) ((1/7:ℝ)*(7*u^6)) u := by
    have := (hasDerivAt_pow 7 u).const_mul (1/7:ℝ)
    simpa using this
  have h := ((h1.sub h2).add h3).sub h4
  convert h using 1
  ring

noncomputable def u8 (x : ℝ) : ℝ := x / Real.sqrt (8 + x^2)

private lemma u8_hasDerivAt (x : ℝ) : HasDerivAt u8 (8 / (Real.sqrt (8 + x^2))^3) x := by
  unfold u8
  have hpos : 0 < 8 + x^2 := by positivity
  have hsqrt_ne : Real.sqrt (8 + x^2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hx2 : HasDerivAt (fun y : ℝ => 8 + y^2) (2*x) x := by
    have h := (hasDerivAt_pow 2 x).const_add 8
    simpa using h
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt (8 + y^2)) (x / Real.sqrt (8 + x^2)) x := by
    have h := hx2.sqrt hpos.ne'
    convert h using 1
    field_simp [hsqrt_ne]
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h := hid.div hs hsqrt_ne
  convert h using 1
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma expr8 : (8:ℝ) ^ ((9:ℝ)/2) = 8192 * Real.sqrt 2 := by
  rw [show (9:ℝ)/2 = (4:ℝ) + 1/2 by norm_num, Real.rpow_add (by norm_num)]
  norm_num
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [← Real.sqrt_eq_rpow, hsqrt8]
  norm_num
  ring

private lemma trial_eq (x : ℝ) :
    (35/(64*Real.sqrt 2)) * (1 + x^2/8)^(-(9:ℝ)/2) =
      (35/32:ℝ) * ((1 - (u8 x)^2)^3 * (8 / (Real.sqrt (8 + x^2))^3)) := by
  unfold u8
  have hpos : 0 < 8 + x^2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (8 + x^2) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : Real.sqrt (8 + x^2) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : (Real.sqrt (8 + x^2))^2 = 8 + x^2 := Real.sq_sqrt hpos.le
  have hbase : 1 + x^2/8 = ((Real.sqrt (8 + x^2))^2)/8 := by rw [hsqrt_sq]; ring
  rw [hbase]
  have h1mu : 1 - (x / Real.sqrt (8 + x^2))^2 = ((8:ℝ) / (Real.sqrt (8 + x^2))^2) := by
    rw [div_pow, hsqrt_sq]
    field_simp [hsqrt_ne]
    ring
  rw [h1mu]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_nonneg : 0 ≤ ((Real.sqrt (8 + x^2))^2 : ℝ) := by positivity
  have hs9 : (((Real.sqrt (8 + x^2))^2 : ℝ) ^ ((9:ℝ)/2)) = (Real.sqrt (8 + x^2))^9 := by
    have hsq : (Real.sqrt (8 + x^2))^2 = (Real.sqrt (8 + x^2)) ^ (2:ℝ) :=
      (Real.rpow_natCast (Real.sqrt (8 + x^2)) 2).symm
    calc
      (((Real.sqrt (8 + x^2))^2 : ℝ) ^ ((9:ℝ)/2))
          = ((Real.sqrt (8 + x^2)) ^ (2:ℝ)) ^ ((9:ℝ)/2) := by rw [hsq]
      _ = (Real.sqrt (8 + x^2)) ^ ((2:ℝ) * ((9:ℝ)/2)) :=
              (Real.rpow_mul hsqrt_pos.le (2:ℝ) ((9:ℝ)/2)).symm
      _ = (Real.sqrt (8 + x^2)) ^ (9:ℝ) := by norm_num
      _ = (Real.sqrt (8 + x^2)) ^ 9 := Real.rpow_natCast _ 9
  have hexp : (-(9:ℝ)/2 : ℝ) = -((9:ℝ)/2) := by norm_num
  rw [hexp]
  rw [Real.rpow_neg (by positivity) ((9:ℝ)/2)]
  rw [Real.div_rpow hs2_nonneg (by norm_num) ((9:ℝ)/2)]
  rw [inv_div, hs9, expr8]
  field_simp [hsqrt_ne, hsqrt2_ne]
  ring


private lemma studentTPDFReal8_eq (x : ℝ) :
    studentTPDFReal 8 x = (35/(64*Real.sqrt 2)) * (1 + x^2/8)^(-(9:ℝ)/2) := by
  unfold studentTPDFReal
  have hgamma9 : Real.Gamma (9/2) = 105 * Real.sqrt Real.pi / 16 := by
    have h := Real.Gamma_nat_add_half 4
    have h' : Real.Gamma (((4 : ℕ) : ℝ) + 1/2) = Real.Gamma (9/2) := by norm_num
    rw [← h']
    rw [h]
    norm_num [Nat.doubleFactorial]
  have hgamma4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num]
    rw [Real.Gamma_nat_eq_factorial 3]
    norm_num
  have hsqrt : Real.sqrt ((8 : ℝ) * Real.pi) = Real.sqrt 8 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp : -((8 : ℝ) + 1) / 2 = -(9:ℝ)/2 := by norm_num
  have harg9 : ((8 : ℝ) + 1) / 2 = 9/2 := by norm_num
  have harg4 : ((8 : ℝ) / 2) = 4 := by norm_num
  rw [hexp, harg9, harg4, hgamma9, hgamma4, hsqrt, hsqrt8]
  field_simp [hpi_pos.ne', hsqrt2.ne']
  ring

private lemma t8PDF_nonneg (x : ℝ) : 0 ≤ studentTPDFReal 8 x := by
  rw [studentTPDFReal8_eq]
  positivity

private lemma t8PDF_bound (x : ℝ) :
    ‖studentTPDFReal 8 x‖ ≤
      (35/(64*Real.sqrt 2)) * (8:ℝ)^((9:ℝ)/2) * (1 + x^2)^(-(9:ℝ)/2) := by
  rw [studentTPDFReal8_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb1_pos : 0 < (1 + x^2)/8 := by positivity
  have hb1_le : (1 + x^2)/8 ≤ 1 + x^2/8 := by nlinarith
  have hle : (1 + x^2/8 : ℝ) ^ (-(9:ℝ)/2) ≤ ((1 + x^2)/8) ^ (-(9:ℝ)/2) := by
    apply Real.rpow_le_rpow_of_nonpos hb1_pos hb1_le
    norm_num
  have hdiv : ((1 + x^2)/8 : ℝ) ^ (-(9:ℝ)/2) =
      8 ^ ((9:ℝ)/2) * (1 + x^2) ^ (-(9:ℝ)/2) := by
    have hnum : 0 ≤ 1 + x^2 := by positivity
    rw [Real.div_rpow hnum (by norm_num) (-(9:ℝ)/2)]
    rw [show (-(9:ℝ)/2 : ℝ) = -(9/2) by norm_num]
    rw [Real.rpow_neg (show 0 ≤ 8 by norm_num) ((9:ℝ)/2)]
    rw [Real.rpow_neg hnum ((9:ℝ)/2)]
    field_simp
  have hconst_nonneg : 0 ≤ (35/(64*Real.sqrt 2) : ℝ) := by positivity
  calc
    (35/(64*Real.sqrt 2) : ℝ) * (1 + x^2/8) ^ (-(9:ℝ)/2)
        ≤ (35/(64*Real.sqrt 2)) * ((1 + x^2)/8) ^ (-(9:ℝ)/2) := by
          gcongr
    _ = (35/(64*Real.sqrt 2)) * (8 ^ ((9:ℝ)/2) * (1 + x^2) ^ (-(9:ℝ)/2)) := by rw [hdiv]
    _ = (35/(64*Real.sqrt 2)) * (8:ℝ)^((9:ℝ)/2) * (1 + x^2)^(-(9:ℝ)/2) := by ring

private lemma t8PDF_continuous : Continuous (studentTPDFReal 8) := by
  have hfun : studentTPDFReal 8 = fun x : ℝ => (35/(64*Real.sqrt 2)) * (1 + x^2/8)^(-(9:ℝ)/2) := by
    funext x; exact studentTPDFReal8_eq x
  rw [hfun]
  have hbase : Continuous (fun x : ℝ => 1 + x^2/8) := by fun_prop
  have hrpow : Continuous (fun x : ℝ => (1 + x^2/8) ^ (-(9:ℝ)/2)) :=
    hbase.rpow_const (fun x => Or.inl (by positivity))
  exact continuous_const.mul hrpow

private lemma t8PDF_integrable : Integrable (studentTPDFReal 8) (volume : Measure ℝ) := by
  have hbase : Integrable (fun x : ℝ => (1 + x^2)^(-(9:ℝ)/2)) (volume : Measure ℝ) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := (volume : Measure ℝ))
      (r := 9) (by norm_num)
    convert h using 1
    norm_num
  have hC := hbase.const_mul ((35/(64*Real.sqrt 2)) * (8:ℝ)^((9:ℝ)/2))
  refine hC.mono' ?_ ?_
  · exact t8PDF_continuous.aestronglyMeasurable
  · filter_upwards with x
    simpa using t8PDF_bound x


private lemma u8_top : Tendsto u8 atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ => x^2) atTop atTop := Filter.tendsto_pow_atTop (by norm_num)
  have hinvpow : Tendsto (fun x : ℝ => (x^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have h8 : Tendsto (fun x : ℝ => 8 * (x^2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (8:ℝ))).mul hinvpow
  have hbase : Tendsto (fun x : ℝ => 8 * (x^2)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using h8.add tendsto_const_nhds
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (8 * (x^2)⁻¹ + 1)) atTop (𝓝 1) := by
    have h0 := (Real.continuous_sqrt.tendsto (1:ℝ)).comp hbase
    simpa only [Function.comp_def, Real.sqrt_one] using h0
  have hinv : Tendsto (fun x : ℝ => (Real.sqrt (8 * (x^2)⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
    simpa using hsqrt.inv₀ (by norm_num)
  refine Tendsto.congr' ?_ hinv
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
  unfold u8
  have hxpos : 0 < x := hx
  have hs : 0 < Real.sqrt (8 + x^2) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < Real.sqrt (8 * (x^2)⁻¹ + 1) := Real.sqrt_pos.mpr (by positivity)
  have hnonneg1 : 0 ≤ x / Real.sqrt (8 + x^2) := (div_pos hxpos hs).le
  have hnonneg2 : 0 ≤ (Real.sqrt (8 * (x^2)⁻¹ + 1))⁻¹ := (inv_pos.mpr hr).le
  apply (sq_eq_sq₀ hnonneg2 hnonneg1).mp
  rw [div_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hx2ne : x^2 ≠ 0 := pow_ne_zero 2 hxpos.ne'
  field_simp [hx2ne]

private lemma u8_bot : Tendsto u8 atBot (𝓝 (-1)) := by
  have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have hcomp : Tendsto (fun x : ℝ => u8 (-x)) atBot (𝓝 1) := u8_top.comp hneg
  have hodd : (fun x : ℝ => u8 (-x)) = fun x => -u8 x := by
    funext x
    unfold u8
    simp only [neg_sq]
    rw [neg_div]
  rw [hodd] at hcomp
  have := hcomp.neg
  simpa using this

noncomputable def Ft8 (x : ℝ) : ℝ := (1:ℝ)/2 + (35/32:ℝ) * P3 (u8 x)

private lemma P3_continuous : Continuous P3 := by
  unfold P3
  fun_prop

private lemma Ft8_hasDerivAt (x : ℝ) : HasDerivAt Ft8 (studentTPDFReal 8 x) x := by
  unfold Ft8
  have hu := u8_hasDerivAt x
  have hp := (P3_hasDerivAt (u8 x)).comp x hu
  have h := (hp.const_mul (35/32:ℝ)).const_add (1/2:ℝ)
  convert h using 1
  · rfl
  · rw [studentTPDFReal8_eq]
    exact trial_eq x

private lemma Ft8_top : Tendsto Ft8 atTop (𝓝 1) := by
  have hcomp : Tendsto (fun x => P3 (u8 x)) atTop (𝓝 (P3 1)) :=
    (P3_continuous.tendsto (1:ℝ)).comp u8_top
  rw [show P3 1 = (16:ℝ)/35 by unfold P3; norm_num] at hcomp
  unfold Ft8
  have h := (hcomp.const_mul (35/32:ℝ)).const_add ((1:ℝ)/2)
  convert h using 1
  norm_num

private lemma Ft8_bot : Tendsto Ft8 atBot (𝓝 0) := by
  have hcomp : Tendsto (fun x => P3 (u8 x)) atBot (𝓝 (P3 (-1))) :=
    (P3_continuous.tendsto (-1:ℝ)).comp u8_bot
  rw [show P3 (-1) = -(16:ℝ)/35 by unfold P3; norm_num] at hcomp
  unfold Ft8
  have h := (hcomp.const_mul (35/32:ℝ)).const_add ((1:ℝ)/2)
  convert h using 1
  norm_num

private lemma integral_t8PDF : ∫ x : ℝ, studentTPDFReal 8 x = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (f := Ft8) (f' := studentTPDFReal 8)
    (m := 0) (n := 1) (fun x => Ft8_hasDerivAt x) t8PDF_integrable Ft8_bot Ft8_top
  simpa using h

private instance t8_isProbabilityMeasure : IsProbabilityMeasure (studentTMeasure 8) := by
  constructor
  unfold studentTMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := t8PDF_integrable
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] studentTPDFReal 8 := ae_of_all _ t8PDF_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [integral_t8PDF]
  simp

private lemma measurable_t8PDF : Measurable (studentTPDFReal 8) := t8PDF_continuous.measurable


private lemma cdf_t8_eq (x : ℝ) : cdf (studentTMeasure 8) x = Ft8 x := by
  have hprob : IsProbabilityMeasure (studentTMeasure 8) := t8_isProbabilityMeasure
  rw [cdf_eq_real]
  unfold studentTMeasure
  rw [withDensity_real_apply_eq_integral
        (μ := (volume : Measure ℝ))
        (f := fun y : ℝ => ENNReal.ofReal (studentTPDFReal 8 y))
        (s := Set.Iic x)
        measurable_t8PDF.ennreal_ofReal.aemeasurable
        (by filter_upwards with y hy; exact ENNReal.ofReal_lt_top)
        measurableSet_Iic.nullMeasurableSet]
  rw [show (∫ y in Set.Iic x, (ENNReal.ofReal (studentTPDFReal 8 y)).toReal ∂(volume : Measure ℝ)) =
      ∫ y in Set.Iic x, studentTPDFReal 8 y ∂(volume : Measure ℝ) from by
    apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    exact ENNReal.toReal_ofReal (t8PDF_nonneg y)]
  have hint : IntegrableOn (studentTPDFReal 8) (Set.Iic x) (volume : Measure ℝ) :=
    t8PDF_integrable.integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (f := Ft8)
    (f' := studentTPDFReal 8) (a := x) (m := 0) (fun y _ => Ft8_hasDerivAt y) hint Ft8_bot
  rw [hftc]
  simp

private lemma t8_cdf_continuous : Continuous (cdf (studentTMeasure 8)) := by
  have hfun : cdf (studentTMeasure 8) = Ft8 := funext cdf_t8_eq
  rw [hfun]
  unfold Ft8
  have hu8_cont : Continuous u8 :=
    continuous_iff_continuousAt.mpr fun x => (u8_hasDerivAt x).continuousAt
  exact continuous_const.add (continuous_const.mul (P3_continuous.comp hu8_cont))

private lemma u8_sq (x : ℝ) : (u8 x)^2 = x^2 / (8 + x^2) := by
  unfold u8
  rw [div_pow, Real.sq_sqrt (by positivity)]

private lemma u8_three_halves_lt_half : u8 ((3:ℝ)/2) < 1/2 := by
  have hu_nonneg : 0 ≤ u8 ((3:ℝ)/2) := by
    unfold u8
    positivity
  have hu_sq : (u8 ((3:ℝ)/2))^2 = (9:ℝ)/41 := by
    rw [u8_sq]
    norm_num
  nlinarith [sq_nonneg (u8 ((3:ℝ)/2))]

private lemma cdf_t8_three_halves_lt : cdf (studentTMeasure 8) ((3:ℝ)/2) < (39:ℝ)/40 := by
  rw [cdf_t8_eq]
  let u := u8 ((3:ℝ)/2)
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]; unfold u8; positivity
  have hu_sq : u^2 = (9:ℝ)/41 := by
    dsimp [u]; rw [u8_sq]; norm_num
  have hu_lt : u < 1/2 := by
    dsimp [u]; exact u8_three_halves_lt_half
  have hcoef : 1 - u^2 + (3/5:ℝ)*u^4 - (1/7:ℝ)*u^6 ≤ (41:ℝ)/50 := by
    have h6 : 0 ≤ (1/7:ℝ)*u^6 := by positivity
    have hu4 : u^4 = ((9:ℝ)/41)^2 := by
      rw [show u^4 = (u^2)^2 by ring, hu_sq]
    rw [hu4]
    norm_num
    linarith
  have hP_eq : P3 u = u * (1 - u^2 + (3/5:ℝ)*u^4 - (1/7:ℝ)*u^6) := by
    unfold P3
    ring
  have hP2 : P3 u ≤ (41:ℝ)/50 * u := by
    rw [hP_eq]
    have h := mul_le_mul_of_nonneg_left hcoef hu_nonneg
    linarith
  have hFt_le : Ft8 ((3:ℝ)/2) ≤ (1:ℝ)/2 + (35/32:ℝ) * ((41:ℝ)/50 * u) := by
    unfold Ft8
    have := mul_le_mul_of_nonneg_left hP2 (by norm_num : (0:ℝ) ≤ 35/32)
    linarith
  have hlin : (1:ℝ)/2 + (35/32:ℝ) * ((41:ℝ)/50 * u) < (39:ℝ)/40 := by
    have hu_le : u ≤ (1:ℝ)/2 := le_of_lt hu_lt
    have hpos1 : 0 ≤ (35:ℝ)/32 := by norm_num
    have hpos2 : 0 ≤ (41:ℝ)/50 := by norm_num
    have h1 : (35/32:ℝ) * ((41/50:ℝ) * u) ≤ (35/32:ℝ) * ((41/50:ℝ) * (1/2)) := by
      gcongr
    have h2 : (35/32:ℝ) * ((41/50:ℝ) * (1/2)) = (287:ℝ)/640 := by norm_num
    linarith
  exact lt_of_le_of_lt hFt_le hlin


private lemma isQuantile_cdfQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.cdf μ (sInf {x : ℝ | p ≤ ProbabilityTheory.cdf μ x}) = p := by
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
    have hxle : p ≤ cdf μ x := hx
    have : cdf μ x ≤ cdf μ M := monotone_cdf μ hxM.le
    have hMx : cdf μ M < p := hM M le_rfl
    linarith
  let q := sInf A
  have hge : ∀ x : ℝ, q < x → p ≤ cdf μ x := by
    intro x hx
    obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hne hx
    have : cdf μ y ≤ cdf μ x := monotone_cdf μ hyx.le
    exact le_trans hyA this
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
    let y := q - ε/2
    have hyq : y < q := by dsimp [y]; linarith
    have hyball : y ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show y - q = -(ε/2) by dsimp [y]; ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ ε/2)]
      linarith
    have hyp : p < cdf μ y := hball hyball
    have hyA : y ∈ A := le_of_lt hyp
    have hle : q ≤ y := csInf_le hbdd hyA
    linarith
  exact le_antisymm h2 h1


private lemma continuous_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim]
  rw [StieltjesFunction.rightLim_eq]
  have hleft_eq : Function.leftLim (cdf μ) x = cdf μ x := by
    have hsingle : (cdf μ).measure {x} = 0 := by
      rw [measure_cdf μ]
      exact measure_singleton x
    rw [StieltjesFunction.measure_singleton] at hsingle
    have hle : Function.leftLim (cdf μ) x ≤ cdf μ x := (monotone_cdf μ).leftLim_le le_rfl
    have hsub_nonneg : 0 ≤ cdf μ x - Function.leftLim (cdf μ) x := sub_nonneg.mpr hle
    have hzero : cdf μ x - Function.leftLim (cdf μ) x = 0 := by
      by_contra hne
      have hpos : 0 < cdf μ x - Function.leftLim (cdf μ) x :=
        lt_of_le_of_ne hsub_nonneg (Ne.symm hne)
      have hof : ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hpos).ne'
      exact hof hsingle
    linarith
  rw [hleft_eq]

private lemma chiSquare8_prob : IsProbabilityMeasure (chiSquareMeasure 8) := by
  unfold chiSquareMeasure
  exact isProbabilityMeasure_gammaMeasure (a := (8:ℝ)/2) (r := 1/2) (by norm_num) (by norm_num)

private instance chiSquare8_nullSingleton : NullSingletonClass (chiSquareMeasure 8) := by
  unfold chiSquareMeasure gammaMeasure
  exact nullSingletonClass_withDensity _

private lemma chiSquare8_cdf_continuous : Continuous (cdf (chiSquareMeasure 8)) :=
  haveI : IsProbabilityMeasure (chiSquareMeasure 8) := chiSquare8_prob
  continuous_cdf_of_nullSingletonClass (chiSquareMeasure 8)

private lemma cdf_chiSquare8_zero : cdf (chiSquareMeasure 8) 0 = 0 := by
  have : IsProbabilityMeasure (chiSquareMeasure 8) := chiSquare8_prob
  unfold chiSquareMeasure
  rw [cdf_gammaMeasure_eq_integral (a := ((8:ℕ):ℝ)/2) (r := (1:ℝ)/2) (by norm_num) (by norm_num) 0]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have hy0 : y ≤ 0 := Set.mem_Iic.mp hy
  unfold gammaPDFReal
  by_cases h : 0 ≤ y
  · have hy_eq : y = 0 := le_antisymm hy0 h
    subst y
    rw [if_pos h]
    rw [show (((8:ℕ):ℝ)/2 - 1) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · simp [h]


private lemma measureReal_Icc_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) = cdf μ b - cdf μ a := by
  have hleft : Function.leftLim (cdf μ) a = cdf μ a :=
    hcont.continuousAt.continuousWithinAt.leftLim_eq
  have hmeas : μ (Set.Icc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
    have h := StieltjesFunction.measure_Icc (cdf μ) a b
    rw [hleft] at h
    rw [measure_cdf μ] at h
    exact h
  rw [Measure.real_def, hmeas]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ hab))

private lemma varianceCovered_iff (S σ2 qL qH : ℝ) (hσ2 : 0 < σ2)
    (hqL : 0 < qL) (hqH : 0 < qH) :
    (((8 : ℝ) * S / qH ≤ σ2 ∧ σ2 ≤ (8 : ℝ) * S / qL) ↔
      (8 : ℝ) * S / σ2 ∈ Set.Icc qL qH) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [le_div_iff₀ hσ2]
      have h2' : σ2 * qL ≤ (8 : ℝ) * S := (le_div_iff₀ hqL).mp h2
      nlinarith
    · rw [div_le_iff₀ hσ2]
      have h1' : (8 : ℝ) * S ≤ σ2 * qH := (div_le_iff₀ hqH).mp h1
      nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hqH]
      have h2' : (8 : ℝ) * S ≤ qH * σ2 := (div_le_iff₀ hσ2).mp h2
      nlinarith
    · rw [le_div_iff₀ hqL]
      have h1' : qL * σ2 ≤ (8 : ℝ) * S := (le_div_iff₀ hσ2).mp h1
      nlinarith

private noncomputable def G8 (x : ℝ) : ℝ :=
  1 - Real.exp (-(x / 2)) * (1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6)

private lemma G8_zero : G8 0 = 0 := by
  unfold G8
  norm_num

private lemma G8_hasDerivAt (x : ℝ) :
    HasDerivAt G8 (x ^ 3 / 96 * Real.exp (-(x / 2))) x := by
  unfold G8
  have hx2 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y / 2)))
      (Real.exp (-(x / 2)) * (-(1 / 2 : ℝ))) x := by
    have h := Real.hasDerivAt_exp (-(x / 2))
    exact h.comp x hx2.neg
  have hpoly : HasDerivAt
      (fun y : ℝ => 1 + y / 2 + (y / 2) ^ 2 / 2 + (y / 2) ^ 3 / 6)
      (1 / 2 + (x / 2) / 2 + (x / 2) ^ 2 / 4) x := by
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) + y / 2) (1 / 2 : ℝ) x :=
      hx2.const_add 1
    have h2 : HasDerivAt (fun y : ℝ => (y / 2) ^ 2 / 2)
        ((2 * (x / 2) ^ (2 - 1) * (1 / 2)) / 2) x := by
      exact ((hx2.pow 2).div_const 2)
    have h3 : HasDerivAt (fun y : ℝ => (y / 2) ^ 3 / 6)
        ((3 * (x / 2) ^ (3 - 1) * (1 / 2)) / 6) x := by
      exact ((hx2.pow 3).div_const 6)
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    ring
  have hmul := hexp.mul hpoly
  have hsub := hmul.const_sub (1 : ℝ)
  convert hsub using 1
  ring

private lemma gammaPDFReal_chi8_eq (y : ℝ) (hy : 0 ≤ y) :
    gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2) y =
      y ^ 3 / 96 * Real.exp (-(y / 2)) := by
  unfold gammaPDFReal
  rw [if_pos hy]
  have h4 : (((8 : ℕ) : ℝ) / 2) = (4 : ℝ) := by norm_num
  have hgamma4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num]
    rw [Real.Gamma_nat_eq_factorial 3]
    norm_num
  have hpow1 : ((1 : ℝ) / 2) ^ (4 : ℝ) = (1 : ℝ) / 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpow2 : y ^ ((4 : ℝ) - 1) = y ^ 3 := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4, hgamma4, hpow1, hpow2]
  have hexp : -((1 / 2 : ℝ) * y) = -(y / 2) := by ring
  rw [hexp]
  ring

private lemma cdf_chiSquare8_eq_G8 (x : ℝ) (hx : 0 ≤ x) :
    cdf (chiSquareMeasure 8) x = G8 x := by
  haveI : IsProbabilityMeasure (chiSquareMeasure 8) := chiSquare8_prob
  unfold chiSquareMeasure
  rw [cdf_gammaMeasure_eq_integral (a := ((8 : ℕ) : ℝ) / 2) (r := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) x]
  have hint_Iic : IntegrableOn (gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2))
      (Set.Iic (0 : ℝ)) (volume : Measure ℝ) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Iic (0 : ℝ))
        (volume : Measure ℝ) :=
      (integrable_zero ℝ ℝ (volume : Measure ℝ)).integrableOn
    refine hzero.congr_fun ?_ measurableSet_Iic
    intro y hy
    have hy0 : y ≤ 0 := Set.mem_Iic.mp hy
    unfold gammaPDFReal
    by_cases h : 0 ≤ y
    · have hyeq : y = 0 := le_antisymm hy0 h
      subst y
      rw [if_pos h, show (((8 : ℕ) : ℝ) / 2 - 1) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    · simp [h]
  have hint_Ioc : IntegrableOn (gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2))
      (Set.Ioc (0 : ℝ) x) (volume : Measure ℝ) := by
    have hc : IntegrableOn (fun y : ℝ => y ^ 3 / 96 * Real.exp (-(y / 2)))
        (Set.Ioc (0 : ℝ) x) (volume : Measure ℝ) := by
      have hcont : Continuous (fun y : ℝ => y ^ 3 / 96 * Real.exp (-(y / 2))) := by
        fun_prop
      exact hcont.integrableOn_Ioc
    refine hc.congr_fun ?_ measurableSet_Ioc
    intro y hy
    exact (gammaPDFReal_chi8_eq y (Set.mem_Ioc.mp hy).1.le).symm
  have hsplit : (∫ y in Set.Iic x, gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2) y) =
      ∫ y in Set.Ioc (0 : ℝ) x, gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2) y := by
    have hzero : (∫ y in Set.Iic (0 : ℝ), gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2) y) = 0 := by
      have h := cdf_chiSquare8_zero
      unfold chiSquareMeasure at h
      rw [cdf_gammaMeasure_eq_integral (a := ((8 : ℕ) : ℝ) / 2) (r := (1 : ℝ) / 2)
        (by norm_num) (by norm_num) 0] at h
      exact h
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) x) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [Set.mem_Iic.mp hy1, (Set.mem_Ioc.mp hy2).1]
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) x = Set.Iic x :=
      Set.Iic_union_Ioc_eq_Iic hx
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint_Iic hint_Ioc,
      hzero, zero_add]
  rw [hsplit]
  have hcongr : (∫ y in Set.Ioc (0 : ℝ) x, gammaPDFReal (((8 : ℕ) : ℝ) / 2) (1 / 2) y) =
      ∫ y in Set.Ioc (0 : ℝ) x, y ^ 3 / 96 * Real.exp (-(y / 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    exact gammaPDFReal_chi8_eq y (Set.mem_Ioc.mp hy).1.le
  rw [hcongr, ← intervalIntegral.integral_of_le hx]
  have hcont : ContinuousOn G8 (Set.Icc (0 : ℝ) x) := by
    intro y _
    exact (G8_hasDerivAt y).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt G8 (y ^ 3 / 96 * Real.exp (-(y / 2))) y :=
    fun y _ => G8_hasDerivAt y
  have hint_iv : IntervalIntegrable
      (fun y : ℝ => y ^ 3 / 96 * Real.exp (-(y / 2))) volume 0 x := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv hint_iv
  rw [G8_zero, sub_zero] at hftc
  exact hftc

private lemma exp_le_of_taylor7 {v r : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hr : (∑ i ∈ Finset.range 7, v ^ i / (i.factorial : ℝ)) +
      v ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ r) :
    Real.exp v ≤ r := by
  have habs : |v| ≤ 1 := by rwa [abs_of_nonneg hv0]
  have hb := Real.exp_bound habs (n := 7) (by norm_num)
  rw [abs_of_nonneg hv0] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  linarith

private lemma le_exp_of_taylor {v r : ℝ} (hv0 : 0 ≤ v) (n : ℕ)
    (hr : r ≤ ∑ i ∈ Finset.range n, v ^ i / (i.factorial : ℝ)) :
    r ≤ Real.exp v :=
  le_trans hr (Real.sum_le_exp_of_nonneg hv0 n)

private lemma cdf_chiSquare8_lt_of_exp_lt {x p : ℝ} (hx : 0 ≤ x) (hp : p < 1)
    (hexp : Real.exp (x / 2) <
      (1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6) / (1 - p)) :
    cdf (chiSquareMeasure 8) x < p := by
  rw [cdf_chiSquare8_eq_G8 x hx]
  unfold G8
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hmul : (1 - p) * Real.exp (x / 2) <
      1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6 := by
    have h := (lt_div_iff₀ h1p).mp hexp
    linarith
  have hneg : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  rw [hneg]
  have hdiv : 1 - p < (Real.exp (x / 2))⁻¹ *
      (1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6) := by
    rw [inv_mul_eq_div, lt_div_iff₀ hexp_pos]
    exact hmul
  linarith

private lemma cdf_chiSquare8_gt_of_exp_gt {x p : ℝ} (hx : 0 ≤ x) (hp : p < 1)
    (hexp : (1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6) / (1 - p) <
      Real.exp (x / 2)) :
    p < cdf (chiSquareMeasure 8) x := by
  rw [cdf_chiSquare8_eq_G8 x hx]
  unfold G8
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hmul : 1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6 <
      (1 - p) * Real.exp (x / 2) := by
    have h := (div_lt_iff₀ h1p).mp hexp
    linarith
  have hneg : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  rw [hneg]
  have hdiv : (Real.exp (x / 2))⁻¹ *
      (1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6) < 1 - p := by
    rw [inv_mul_eq_div, div_lt_iff₀ hexp_pos]
    exact hmul
  linarith

private lemma cdf_chiSquare8_2179_lt :
    cdf (chiSquareMeasure 8) ((2179 : ℝ) / 1000) < (1 : ℝ) / 40 := by
  apply cdf_chiSquare8_lt_of_exp_lt (by norm_num) (by norm_num)
  have hv : Real.exp ((2179 : ℝ) / 4000) ≤ (86209 : ℝ) / 50000 := by
    apply exp_le_of_taylor7 (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : Real.exp (((2179 : ℝ) / 1000) / 2) ≤ ((86209 : ℝ) / 50000) ^ 2 := by
    rw [show ((2179 : ℝ) / 1000) / 2 = ((2 : ℕ) : ℝ) * ((2179 : ℝ) / 4000) by norm_num,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hv 2
  have hnum : ((86209 : ℝ) / 50000) ^ 2 <
      (1 + (2179 : ℝ) / 1000 / 2 + ((2179 : ℝ) / 1000 / 2) ^ 2 / 2 +
        ((2179 : ℝ) / 1000 / 2) ^ 3 / 6) / (1 - (1 : ℝ) / 40) := by
    norm_num
  exact lt_of_le_of_lt hpow hnum

private lemma cdf_chiSquare8_2180_gt :
    (1 : ℝ) / 40 < cdf (chiSquareMeasure 8) ((2180 : ℝ) / 1000) := by
  apply cdf_chiSquare8_gt_of_exp_gt (by norm_num) (by norm_num)
  have hv : (344921 : ℝ) / 200000 ≤ Real.exp ((2180 : ℝ) / 4000) := by
    apply le_exp_of_taylor (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : ((344921 : ℝ) / 200000) ^ 2 ≤ Real.exp (((2180 : ℝ) / 1000) / 2) := by
    rw [show ((2180 : ℝ) / 1000) / 2 = ((2 : ℕ) : ℝ) * ((2180 : ℝ) / 4000) by norm_num,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hv 2
  have hnum : (1 + (2180 : ℝ) / 1000 / 2 + ((2180 : ℝ) / 1000 / 2) ^ 2 / 2 +
      ((2180 : ℝ) / 1000 / 2) ^ 3 / 6) / (1 - (1 : ℝ) / 40) <
      ((344921 : ℝ) / 200000) ^ 2 := by
    norm_num
  exact lt_of_lt_of_le hnum hpow

private lemma cdf_chiSquare8_17534_lt :
    cdf (chiSquareMeasure 8) ((17534 : ℝ) / 1000) < (39 : ℝ) / 40 := by
  apply cdf_chiSquare8_lt_of_exp_lt (by norm_num) (by norm_num)
  have hv : Real.exp ((17534 : ℝ) / 32000) ≤ (172969 : ℝ) / 100000 := by
    apply exp_le_of_taylor7 (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : Real.exp (((17534 : ℝ) / 1000) / 2) ≤ ((172969 : ℝ) / 100000) ^ 16 := by
    rw [show ((17534 : ℝ) / 1000) / 2 = ((16 : ℕ) : ℝ) * ((17534 : ℝ) / 32000) by norm_num,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hv 16
  have hnum : ((172969 : ℝ) / 100000) ^ 16 <
      (1 + (17534 : ℝ) / 1000 / 2 + ((17534 : ℝ) / 1000 / 2) ^ 2 / 2 +
        ((17534 : ℝ) / 1000 / 2) ^ 3 / 6) / (1 - (39 : ℝ) / 40) := by
    norm_num
  exact lt_of_le_of_lt hpow hnum

private lemma cdf_chiSquare8_17535_gt :
    (39 : ℝ) / 40 < cdf (chiSquareMeasure 8) ((17535 : ℝ) / 1000) := by
  apply cdf_chiSquare8_gt_of_exp_gt (by norm_num) (by norm_num)
  have hv : (172973 : ℝ) / 100000 ≤ Real.exp ((17535 : ℝ) / 32000) := by
    apply le_exp_of_taylor (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : ((172973 : ℝ) / 100000) ^ 16 ≤ Real.exp (((17535 : ℝ) / 1000) / 2) := by
    rw [show ((17535 : ℝ) / 1000) / 2 = ((16 : ℕ) : ℝ) * ((17535 : ℝ) / 32000) by norm_num,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hv 16
  have hnum : (1 + (17535 : ℝ) / 1000 / 2 + ((17535 : ℝ) / 1000 / 2) ^ 2 / 2 +
      ((17535 : ℝ) / 1000 / 2) ^ 3 / 6) / (1 - (39 : ℝ) / 40) <
      ((172973 : ℝ) / 100000) ^ 16 := by
    norm_num
  exact lt_of_lt_of_le hnum hpow

private lemma Ft8_neg (x : ℝ) : Ft8 (-x) = 1 - Ft8 x := by
  unfold Ft8 P3 u8
  simp only [neg_sq, neg_div]
  ring

theorem p3_5_1 : p3_5_1_stmt := by
  intro Ω _ P hP X μ σ ω0 hσ hsample hpivot hmean hvar
  let qLow := cdfQuantile (chiSquareMeasure 8) (1 / 40)
  let qHigh := cdfQuantile (chiSquareMeasure 8) (39 / 40)
  let ci := varianceConfidenceInterval 9 (sampleVariance X ω0) qLow qHigh
  change IsQuantile (chiSquareMeasure 8) (1 / 40) qLow ∧
    IsQuantile (chiSquareMeasure 8) (39 / 40) qHigh ∧
    ((2179 : ℝ) / 1000 < qLow ∧ qLow < (2180 : ℝ) / 1000) ∧
    ((17534 : ℝ) / 1000 < qHigh ∧ qHigh < (17535 : ℝ) / 1000) ∧
    P.real {ω : Ω | VarianceCovered 9 σ X ω qLow qHigh} = (19 : ℝ) / 20 ∧
    ci = (((72 : ℝ) / 25) / qHigh, ((72 : ℝ) / 25) / qLow) ∧
    ((1642 : ℝ) / 10000 < ci.1 ∧ ci.1 < (1643 : ℝ) / 10000) ∧
    ((1321 : ℝ) / 1000 < ci.2 ∧ ci.2 < (1322 : ℝ) / 1000)
  haveI : IsProbabilityMeasure (chiSquareMeasure 8) := chiSquare8_prob
  have hqLowQ : IsQuantile (chiSquareMeasure 8) (1 / 40) qLow := by
    simpa [IsQuantile, cdfQuantile, qLow] using
      isQuantile_cdfQuantile (chiSquareMeasure 8) chiSquare8_cdf_continuous
        (by norm_num) (by norm_num)
  have hqHighQ : IsQuantile (chiSquareMeasure 8) (39 / 40) qHigh := by
    simpa [IsQuantile, cdfQuantile, qHigh] using
      isQuantile_cdfQuantile (chiSquareMeasure 8) chiSquare8_cdf_continuous
        (by norm_num) (by norm_num)
  have hqLow_cdf : cdf (chiSquareMeasure 8) qLow = (1 : ℝ) / 40 := hqLowQ
  have hqHigh_cdf : cdf (chiSquareMeasure 8) qHigh = (39 : ℝ) / 40 := hqHighQ
  have hqLow_gt : (2179 : ℝ) / 1000 < qLow := by
    by_contra hle
    have hmono := monotone_cdf (chiSquareMeasure 8) (le_of_not_gt hle)
    rw [hqLow_cdf] at hmono
    linarith [cdf_chiSquare8_2179_lt]
  have hqLow_lt : qLow < (2180 : ℝ) / 1000 := by
    by_contra hle
    have hmono := monotone_cdf (chiSquareMeasure 8) (le_of_not_gt hle)
    rw [hqLow_cdf] at hmono
    linarith [cdf_chiSquare8_2180_gt]
  have hqHigh_gt : (17534 : ℝ) / 1000 < qHigh := by
    by_contra hle
    have hmono := monotone_cdf (chiSquareMeasure 8) (le_of_not_gt hle)
    rw [hqHigh_cdf] at hmono
    linarith [cdf_chiSquare8_17534_lt]
  have hqHigh_lt : qHigh < (17535 : ℝ) / 1000 := by
    by_contra hle
    have hmono := monotone_cdf (chiSquareMeasure 8) (le_of_not_gt hle)
    rw [hqHigh_cdf] at hmono
    linarith [cdf_chiSquare8_17535_gt]
  have hqLow_pos : 0 < qLow := by linarith
  have hqHigh_pos : 0 < qHigh := by linarith
  have hq_le : qLow ≤ qHigh := by linarith
  have hpivot8 : HasLaw (chiSquarePivot 9 σ X) (chiSquareMeasure 8) P := by
    simpa [HasChiSquarePivot] using hpivot
  have hset : {ω : Ω | VarianceCovered 9 σ X ω qLow qHigh} =
      {ω : Ω | chiSquarePivot 9 σ X ω ∈ Set.Icc qLow qHigh} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    unfold VarianceCovered varianceConfidenceInterval chiSquarePivot
    norm_num
    change (((8 : ℝ) * sampleVariance X ω / qHigh ≤ σ ^ 2 ∧
        σ ^ 2 ≤ (8 : ℝ) * sampleVariance X ω / qLow) ↔
      (8 : ℝ) * sampleVariance X ω / σ ^ 2 ∈ Set.Icc qLow qHigh)
    exact varianceCovered_iff (sampleVariance X ω) (σ ^ 2) qLow qHigh
      (sq_pos_of_pos hσ) hqLow_pos hqHigh_pos
  have hcoverage : P.real {ω : Ω | VarianceCovered 9 σ X ω qLow qHigh} = (19 : ℝ) / 20 := by
    have hcov0 : P.real {ω : Ω | chiSquarePivot 9 σ X ω ∈ Set.Icc qLow qHigh} =
        (chiSquareMeasure 8).real (Set.Icc qLow qHigh) := by
      have h := hpivot8.measureReal_eq (p := fun y : ℝ => y ∈ Set.Icc qLow qHigh)
        measurableSet_Icc
      simpa only [Set.mem_ofPred_eq, Set.setOf_mem_eq] using h
    rw [hset, hcov0]
    have hIcc := measureReal_Icc_eq_cdf_sub (chiSquareMeasure 8)
      chiSquare8_cdf_continuous hq_le
    rw [hIcc, hqLow_cdf, hqHigh_cdf]
    norm_num
  have hendpoint : ci = (((72 : ℝ) / 25) / qHigh, ((72 : ℝ) / 25) / qLow) := by
    dsimp [ci]
    unfold varianceConfidenceInterval
    rw [hvar]
    norm_num
  have hci1 : (1642 : ℝ) / 10000 < ci.1 ∧ ci.1 < (1643 : ℝ) / 10000 := by
    rw [hendpoint]
    constructor
    · have h1 : ((72 : ℝ) / 25) / ((17535 : ℝ) / 1000) < ((72 : ℝ) / 25) / qHigh :=
        div_lt_div_of_pos_left (by norm_num) hqHigh_pos hqHigh_lt
      have h2 : (1642 : ℝ) / 10000 < ((72 : ℝ) / 25) / ((17535 : ℝ) / 1000) := by norm_num
      exact lt_trans h2 h1
    · have h1 : ((72 : ℝ) / 25) / qHigh < ((72 : ℝ) / 25) / ((17534 : ℝ) / 1000) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hqHigh_gt
      have h2 : ((72 : ℝ) / 25) / ((17534 : ℝ) / 1000) < (1643 : ℝ) / 10000 := by norm_num
      exact lt_trans h1 h2
  have hci2 : (1321 : ℝ) / 1000 < ci.2 ∧ ci.2 < (1322 : ℝ) / 1000 := by
    rw [hendpoint]
    constructor
    · have h1 : ((72 : ℝ) / 25) / ((2180 : ℝ) / 1000) < ((72 : ℝ) / 25) / qLow :=
        div_lt_div_of_pos_left (by norm_num) hqLow_pos hqLow_lt
      have h2 : (1321 : ℝ) / 1000 < ((72 : ℝ) / 25) / ((2180 : ℝ) / 1000) := by norm_num
      exact lt_trans h2 h1
    · have h1 : ((72 : ℝ) / 25) / qLow < ((72 : ℝ) / 25) / ((2179 : ℝ) / 1000) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hqLow_gt
      have h2 : ((72 : ℝ) / 25) / ((2179 : ℝ) / 1000) < (1322 : ℝ) / 1000 := by norm_num
      exact lt_trans h1 h2
  exact ⟨hqLowQ, hqHighQ, ⟨hqLow_gt, hqLow_lt⟩, ⟨hqHigh_gt, hqHigh_lt⟩,
    hcoverage, hendpoint, hci1, hci2⟩

theorem p3_5_2 : p3_5_2_stmt := by
  intro Ω _ P hP X μ σ ω0 hσ hsample hpivot hH0 hmean hvar
  let tStat : Ω → ℝ := sampleTStatistic 9 15 X
  let q := cdfQuantile (studentTMeasure 8) (1 - alpha35 / 2)
  change IsQuantile (studentTMeasure 8) (1 - alpha35 / 2) q ∧
    P.real {ω : Ω | q < |tStat ω|} = (1 : ℝ) / 20 ∧
    tStat ω0 = (3 : ℝ) / 2 ∧
    tTestNotRejectTwoSided (tStat ω0) q
  have hprob : IsProbabilityMeasure (studentTMeasure 8) := t8_isProbabilityMeasure
  have hp0 : (0 : ℝ) < 1 - alpha35 / 2 := by norm_num [alpha35]
  have hp1 : 1 - alpha35 / 2 < (1 : ℝ) := by norm_num [alpha35]
  have hqQ : IsQuantile (studentTMeasure 8) (1 - alpha35 / 2) q := by
    simpa [IsQuantile, cdfQuantile, q] using
      isQuantile_cdfQuantile (studentTMeasure 8) t8_cdf_continuous hp0 hp1
  have hq_cdf : cdf (studentTMeasure 8) q = (39 : ℝ) / 40 := by
    have h := hqQ
    change cdf (studentTMeasure 8) q = 1 - alpha35 / 2 at h
    rw [h]
    norm_num [alpha35]
  have hμ : μ = 15 := hH0
  have hsqrt : Real.sqrt (((9 : ℝ) / 25) / ((9 : ℕ) : ℝ)) = (1 : ℝ) / 5 := by
    rw [show (((9 : ℝ) / 25) / ((9 : ℕ) : ℝ)) = (1 / 5 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have ht : tStat ω0 = (3 : ℝ) / 2 := by
    dsimp [tStat]
    unfold sampleTStatistic
    rw [hmean, hvar, hsqrt]
    norm_num
  have hq_gt : (3 : ℝ) / 2 < q := by
    by_contra hle
    have hqle : q ≤ (3 : ℝ) / 2 := le_of_not_gt hle
    have hmono : cdf (studentTMeasure 8) q ≤ cdf (studentTMeasure 8) ((3 : ℝ) / 2) :=
      monotone_cdf (studentTMeasure 8) hqle
    rw [hq_cdf] at hmono
    linarith [cdf_t8_three_halves_lt]
  have hlaw_t : HasLaw tStat (studentTMeasure 8) P := by
    have hpiv : HasLaw (sampleTStatistic 9 μ X) (studentTMeasure 8) P := by
      unfold HasStudentTPivot at hpivot
      norm_num at hpivot
      exact hpivot
    simpa [tStat, hμ] using hpiv
  have hrej_prob : P.real {ω : Ω | q < |tStat ω|} = (1 : ℝ) / 20 := by
    have hset_eq : {y : ℝ | q < |y|} = (Set.Icc (-q) q)ᶜ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
    have hmeas_set : MeasurableSet {y : ℝ | q < |y|} := by
      rw [hset_eq]
      exact measurableSet_Icc.compl
    have hlaw_eq : P.real {ω : Ω | q < |tStat ω|} =
        (studentTMeasure 8).real {y : ℝ | q < |y|} := by
      simpa using hlaw_t.measureReal_eq (p := fun y : ℝ => q < |y|) hmeas_set
    have hneg_cdf : cdf (studentTMeasure 8) (-q) = (1 : ℝ) / 40 := by
      rw [cdf_t8_eq (-q), Ft8_neg, ← cdf_t8_eq q, hq_cdf]
      norm_num
    rw [hlaw_eq, hset_eq, probReal_compl_eq_one_sub measurableSet_Icc]
    rw [measureReal_Icc_eq_cdf_sub (studentTMeasure 8) t8_cdf_continuous (by linarith)]
    rw [hq_cdf, hneg_cdf]
    norm_num
  have hnot : tTestNotRejectTwoSided (tStat ω0) q := by
    unfold tTestNotRejectTwoSided
    rw [ht, abs_of_pos (by norm_num)]
    exact hq_gt
  exact ⟨hqQ, hrej_prob, ht, hnot⟩

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2021_fall.p3_5
