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
set_option linter.style.longLine false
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
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := (volume : Measure ℝ)) (r := 9) (by norm_num)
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

theorem p3_5_1 : p3_5_1_stmt := by
  intro Ω _ P hP X μ σ ω0 hσ hsample hpivot hmean hvar
  let qLow := cdfQuantile (chiSquareMeasure 8) (1 / 40)
  let qHigh := cdfQuantile (chiSquareMeasure 8) (39 / 40)
  change IsQuantile (chiSquareMeasure 8) (1 / 40) qLow ∧
    IsQuantile (chiSquareMeasure 8) (39 / 40) qHigh ∧
    P.real {ω : Ω | VarianceCovered 9 σ X ω qLow qHigh} = (19 : ℝ) / 20 ∧
    varianceConfidenceInterval 9 (sampleVariance X ω0) qLow qHigh =
      (((72 : ℝ) / 25) / qHigh, ((72 : ℝ) / 25) / qLow)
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
  have hqLow_pos : 0 < qLow := by
    by_contra hle
    have hqle0 : qLow ≤ 0 := le_of_not_gt hle
    have hmono : cdf (chiSquareMeasure 8) qLow ≤ cdf (chiSquareMeasure 8) 0 :=
      monotone_cdf (chiSquareMeasure 8) hqle0
    rw [hqLow_cdf, cdf_chiSquare8_zero] at hmono
    norm_num at hmono
  have hqHigh_pos : 0 < qHigh := by
    by_contra hle
    have hqle0 : qHigh ≤ 0 := le_of_not_gt hle
    have hmono : cdf (chiSquareMeasure 8) qHigh ≤ cdf (chiSquareMeasure 8) 0 :=
      monotone_cdf (chiSquareMeasure 8) hqle0
    rw [hqHigh_cdf, cdf_chiSquare8_zero] at hmono
    norm_num at hmono
  have hq_le : qLow ≤ qHigh := by
    by_contra hle
    have hgt : qHigh < qLow := lt_of_not_ge hle
    have hmono : cdf (chiSquareMeasure 8) qHigh ≤ cdf (chiSquareMeasure 8) qLow :=
      monotone_cdf (chiSquareMeasure 8) hgt.le
    rw [hqLow_cdf, hqHigh_cdf] at hmono
    norm_num at hmono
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
  have hendpoint : varianceConfidenceInterval 9 (sampleVariance X ω0) qLow qHigh =
      (((72 : ℝ) / 25) / qHigh, ((72 : ℝ) / 25) / qLow) := by
    unfold varianceConfidenceInterval
    rw [hvar]
    norm_num
  exact ⟨hqLowQ, hqHighQ, hcoverage, hendpoint⟩

theorem p3_5_2 : p3_5_2_stmt := by
  intro Ω _ P hP X μ σ ω0 hσ hsample hpivot hH0 hmean hvar
  let q := cdfQuantile (studentTMeasure 8) (1 - alpha35 / 2)
  change IsQuantile (studentTMeasure 8) (1 - alpha35 / 2) q ∧
    sampleTStatistic 9 μ X ω0 = (3 : ℝ) / 2 ∧
    tTestNotRejectTwoSided (sampleTStatistic 9 μ X ω0) q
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
  have ht : sampleTStatistic 9 μ X ω0 = (3 : ℝ) / 2 := by
    unfold sampleTStatistic
    rw [hmean, hvar, hμ, hsqrt]
    norm_num
  have hq_gt : (3 : ℝ) / 2 < q := by
    by_contra hle
    have hqle : q ≤ (3 : ℝ) / 2 := le_of_not_gt hle
    have hmono : cdf (studentTMeasure 8) q ≤ cdf (studentTMeasure 8) ((3 : ℝ) / 2) :=
      monotone_cdf (studentTMeasure 8) hqle
    rw [hq_cdf] at hmono
    linarith [cdf_t8_three_halves_lt]
  have hnot : tTestNotRejectTwoSided (sampleTStatistic 9 μ X ω0) q := by
    unfold tTestNotRejectTwoSided
    rw [ht, abs_of_pos (by norm_num)]
    exact hq_gt
  exact ⟨hqQ, ht, hnot⟩

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.final.y2021_fall.p3_5
