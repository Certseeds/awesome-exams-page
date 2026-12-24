module

public import awesome_exams.ma212.final.y2021_fall.p3_6.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2021_fall.p3_6

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

public section

private noncomputable def wF (x : ℝ) : ℝ := 3 * Real.sqrt (x / (14 + 9*x))

private lemma wF_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt wF (21 / ((14 + 9*x)^2 * Real.sqrt (x / (14 + 9*x)))) x := by
  unfold wF
  have hD : 14 + 9*x ≠ 0 := by positivity
  have hq_pos : 0 < x / (14 + 9*x) := by positivity
  have hq_ne : x / (14 + 9*x) ≠ 0 := hq_pos.ne'
  have hden : HasDerivAt (fun y : ℝ => 14 + 9*y) 9 x := by
    have h := (hasDerivAt_id x).const_mul (9:ℝ)
    have h2 := h.const_add (14:ℝ)
    simpa using h2
  have hq : HasDerivAt (fun y : ℝ => y / (14 + 9*y)) (14 / (14 + 9*x)^2) x := by
    have h := (hasDerivAt_id x).div hden hD
    have hfun : (id / fun y : ℝ => 14 + 9*y) = fun y => y / (14 + 9*y) := by
      funext y; simp
    rw [hfun] at h
    convert h using 1
    field_simp [hD]
    simp only [id_eq]
    ring
  have hs := (Real.hasDerivAt_sqrt hq_ne).comp x hq
  have hs' : HasDerivAt (fun y : ℝ => Real.sqrt (y / (14 + 9*y)))
      ((14 / (14 + 9*x)^2) / (2 * Real.sqrt (x / (14 + 9*x)))) x := by
    convert hs using 1
    · funext y; rfl
    · field_simp [hq_ne]
  have h3 := hs'.const_mul (3:ℝ)
  convert h3 using 1
  field_simp [hq_ne, hD]
  ring

private lemma wF_sq (x : ℝ) (hx : 0 < x) :
    (wF x)^2 = 9*x / (14 + 9*x) := by
  unfold wF
  have hD : 14 + 9*x ≠ 0 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hD]
  ring

private lemma wF_one_sub_sq (x : ℝ) (hx : 0 < x) :
    1 - (wF x)^2 = 14 / (14 + 9*x) := by
  rw [wF_sq x hx]
  have hD : 14 + 9*x ≠ 0 := by positivity
  field_simp [hD]
  ring

private noncomputable def GR36 : ℝ :=
  Real.Gamma ((23 : ℝ) / 2) /
    (Real.Gamma ((9 : ℝ) / 2) * Real.Gamma (7 : ℝ))

private lemma rpow_x_seven_halves (x : ℝ) (hx : 0 < x) :
    x ^ ((7:ℝ)/2) = x^3 * Real.sqrt x := by
  rw [show (7:ℝ)/2 = (3:ℝ) + 1/2 by norm_num, Real.rpow_add hx]
  have h3 : x ^ (3:ℝ) = x^3 := Real.rpow_natCast x 3
  rw [h3]
  rw [← Real.sqrt_eq_rpow]

private lemma rpow_D_neg (x : ℝ) (hx : 0 < x) :
    (14 + 9*x : ℝ) ^ (-(23:ℝ)/2) =
      1 / ((14 + 9*x)^11 * Real.sqrt (14 + 9*x)) := by
  have hD : 0 < 14 + 9*x := by positivity
  rw [show (-(23:ℝ)/2 : ℝ) = -((23:ℝ)/2) by norm_num]
  rw [Real.rpow_neg hD.le]
  rw [show (23:ℝ)/2 = (11:ℝ) + 1/2 by norm_num, Real.rpow_add hD]
  have h11 : (14 + 9*x : ℝ) ^ (11:ℝ) = (14 + 9*x)^11 := Real.rpow_natCast _ 11
  rw [h11, ← Real.sqrt_eq_rpow, one_div]

private lemma fPDF_9_14_simpl (x : ℝ) (hx : 0 < x) :
    fPDFReal 9 14 x = GR36 * (3^9 * (14:ℝ)^7) *
      (x^3 * Real.sqrt x / ((14 + 9*x)^11 * Real.sqrt (14 + 9*x))) := by
  unfold fPDFReal
  rw [if_pos hx]
  have hD : 0 < 14 + 9*x := by positivity
  have harg1 : ((9:ℝ) + 14)/2 = (23:ℝ)/2 := by norm_num
  have harg2 : (9:ℝ)/2 - 1 = (7:ℝ)/2 := by norm_num
  have harg3 : (14:ℝ)/2 = (7:ℝ) := by norm_num
  have harg4 : -((9:ℝ) + 14)/2 = -((23:ℝ)/2) := by norm_num
  rw [harg1, harg2, harg3, harg4]
  change GR36 * ((9:ℝ)/14) ^ ((9:ℝ)/2) * x ^ ((7:ℝ)/2) *
      (1 + ((9:ℝ)/14) * x) ^ (-((23:ℝ)/2)) = _
  have hbase : 1 + ((9:ℝ)/14) * x = (14 + 9*x)/14 := by field_simp
  rw [hbase]
  rw [rpow_x_seven_halves x hx]
  have hexp : (-((23:ℝ)/2) : ℝ) = -((23:ℝ)/2) := rfl
  rw [Real.div_rpow hD.le (by norm_num : (0:ℝ) ≤ 14) (-((23:ℝ)/2))]
  rw [Real.rpow_neg hD.le ((23:ℝ)/2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 14) ((23:ℝ)/2)]
  have hDpow : ((14 + 9*x : ℝ) ^ ((23:ℝ)/2)) = (14 + 9*x)^11 * Real.sqrt (14 + 9*x) := by
    rw [show (23:ℝ)/2 = (11:ℝ)+1/2 by norm_num, Real.rpow_add hD]
    have h11 : (14 + 9*x : ℝ) ^ (11:ℝ) = (14 + 9*x)^11 := Real.rpow_natCast _ 11
    rw [h11, ← Real.sqrt_eq_rpow]
  have h14pow : ((14:ℝ) ^ ((23:ℝ)/2)) = (14:ℝ)^11 * Real.sqrt 14 := by
    rw [show (23:ℝ)/2 = (11:ℝ) + 1/2 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<14)]
    have h11 : (14:ℝ) ^ (11:ℝ) = (14:ℝ)^11 := Real.rpow_natCast _ 11
    rw [h11, ← Real.sqrt_eq_rpow]
  have h14_92 : ((14:ℝ) ^ ((9:ℝ)/2)) = (14:ℝ)^4 * Real.sqrt 14 := by
    rw [show (9:ℝ)/2 = (4:ℝ) + 1/2 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<14)]
    have h4 : (14:ℝ) ^ (4:ℝ) = (14:ℝ)^4 := Real.rpow_natCast _ 4
    rw [h4, ← Real.sqrt_eq_rpow]
  have h9_92 : ((9:ℝ) ^ ((9:ℝ)/2)) = (3:ℝ)^9 := by
    have hsplit : (9:ℝ)/2 = (4:ℝ) + 1/2 := by norm_num
    rw [hsplit]
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 9)]
    have h4 : (9:ℝ) ^ (4:ℝ) = (9:ℝ)^4 := Real.rpow_natCast _ 4
    rw [h4, ← Real.sqrt_eq_rpow]
    have hsqrt9 : Real.sqrt (9:ℝ) = 3 := by
      rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]
    norm_num
  rw [hDpow, h14pow]
  rw [show ((9:ℝ)/14) = (9:ℝ)/(14:ℝ) by norm_num]
  rw [Real.div_rpow (by norm_num) (by norm_num) ((9:ℝ)/2), h9_92, h14_92]
  have h14pos : (14:ℝ) ≠ 0 := by norm_num
  have hsqrt14 : Real.sqrt (14:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hDne : (14 + 9*x) ≠ 0 := hD.ne'
  have hsqrtD : Real.sqrt (14 + 9*x) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [h14pos, hsqrt14, hDne, hsqrtD]

private lemma deriv_factor_eq (x : ℝ) (hx : 0 < x) :
    2 * (wF x)^8 * (1 - (wF x)^2)^6 *
      (21 / ((14 + 9*x)^2 * Real.sqrt (x / (14 + 9*x)))) =
    (3^9 * (14:ℝ)^7) *
      (x^3 * Real.sqrt x / ((14 + 9*x)^11 * Real.sqrt (14 + 9*x))) := by
  have hDpos : 0 < 14 + 9*x := by positivity
  have hD : (14 + 9*x) ≠ 0 := hDpos.ne'
  have hsqD : Real.sqrt (14 + 9*x) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hw8 : (wF x)^8 = ((9*x)/(14+9*x))^4 := by
    rw [show (wF x)^8 = ((wF x)^2)^4 by ring, wF_sq x hx]
  rw [hw8, wF_one_sub_sq x hx]
  rw [Real.sqrt_div hx.le (14+9*x)]
  field_simp [hD, hsqD, hsqx]
  rw [Real.sq_sqrt hDpos.le, Real.sq_sqrt hx.le]
  ring

private noncomputable def P21 (w : ℝ) : ℝ :=
  2 * (w^9/9 - 6*w^11/11 + 15*w^13/13 - 20*w^15/15 + 15*w^17/17 - 6*w^19/19 + w^21/21)

private lemma P21_hasDerivAt (w : ℝ) : HasDerivAt P21 (2*w^8*(1-w^2)^6) w := by
  unfold P21
  have hpow : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x^n) (n*w^(n-1)) w := by
    intro n; simpa using (hasDerivAt_pow n w)
  have h9 := (hpow 9).div_const 9
  have h11 := ((hpow 11).const_mul 6).div_const 11
  have h13 := ((hpow 13).const_mul 15).div_const 13
  have h15 := ((hpow 15).const_mul 20).div_const 15
  have h17 := ((hpow 17).const_mul 15).div_const 17
  have h19 := ((hpow 19).const_mul 6).div_const 19
  have h21 := (hpow 21).div_const 21
  have hd : HasDerivAt
      (fun x : ℝ =>
        x^9/9 - 6*x^11/11 + 15*x^13/13 - 20*x^15/15 + 15*x^17/17 - 6*x^19/19 + x^21/21)
      (w^8 - 6*w^10 + 15*w^12 - 20*w^14 + 15*w^16 - 6*w^18 + w^20) w := by
    have hsub1 := h9.sub h11
    have hadd1 := hsub1.add h13
    have hsub2 := hadd1.sub h15
    have hadd2 := hsub2.add h17
    have hsub3 := hadd2.sub h19
    have hadd3 := hsub3.add h21
    convert hadd3 using 1
    ring
  have hc := hd.const_mul 2
  convert hc using 1
  ring

private lemma P21_continuous : Continuous P21 := by
  unfold P21
  fun_prop

private noncomputable def FF (x : ℝ) : ℝ := GR36 * P21 (wF x)

private lemma FF_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt FF (fPDFReal 9 14 x) x := by
  unfold FF
  have hw := wF_hasDerivAt x hx
  have hp := (P21_hasDerivAt (wF x)).comp x hw
  have h := hp.const_mul GR36
  convert h using 1
  · rfl
  · rw [fPDF_9_14_simpl x hx, deriv_factor_eq x hx]
    ring

private lemma gamma23_half : Real.Gamma ((23:ℝ)/2) = (13749310575 * Real.sqrt Real.pi) / 2048 := by
  have h := Real.Gamma_nat_add_half 11
  have h' : Real.Gamma (((11 : ℕ) : ℝ) + 1/2) = Real.Gamma ((23:ℝ)/2) := by norm_num
  rw [← h']
  rw [h]
  norm_num [Nat.doubleFactorial]

private lemma gamma9_half : Real.Gamma ((9:ℝ)/2) = (105 * Real.sqrt Real.pi) / 16 := by
  have h := Real.Gamma_nat_add_half 4
  have h' : Real.Gamma (((4 : ℕ) : ℝ) + 1/2) = Real.Gamma ((9:ℝ)/2) := by norm_num
  rw [← h']
  rw [h]
  norm_num [Nat.doubleFactorial]

private lemma gamma7 : Real.Gamma (7:ℝ) = 720 := by
  rw [show (7:ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num]
  rw [Real.Gamma_nat_eq_factorial 6]
  norm_num

private lemma GR36_eq : GR36 = (2909907 : ℝ)/2048 := by
  unfold GR36
  rw [gamma23_half, gamma9_half, gamma7]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  norm_num

private lemma FF_zero : FF 0 = 0 := by
  unfold FF wF P21
  norm_num [Real.sqrt_zero]

private lemma FF_continuousWithinAt_zero : ContinuousWithinAt FF (Set.Ici 0) 0 := by
  unfold FF
  have hw : ContinuousWithinAt wF (Set.Ici 0) 0 := by
    unfold wF
    have hq : ContinuousWithinAt (fun x : ℝ => x / (14 + 9*x)) (Set.Ici 0) 0 := by
      have hnum : ContinuousWithinAt (fun x : ℝ => x) (Set.Ici 0) 0 := continuousWithinAt_id
      have hden : ContinuousWithinAt (fun x : ℝ => 14 + 9*x) (Set.Ici 0) 0 := by fun_prop
      exact hnum.div hden (by norm_num)
    exact (hq.sqrt).const_mul (3:ℝ)
  have hp : Continuous P21 := P21_continuous
  exact continuousWithinAt_const.mul (hp.continuousAt.comp_continuousWithinAt hw)

private lemma wF_top : Tendsto wF atTop (𝓝 1) := by
  have h14 : Tendsto (fun x : ℝ => 14/x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (14:ℝ))).div_atTop tendsto_id
  have hden : Tendsto (fun x : ℝ => 9 + 14/x) atTop (𝓝 9) := by
    simpa using h14.const_add (9:ℝ)
  have hquot : Tendsto (fun x : ℝ => (9:ℝ)/(9 + 14/x)) atTop (𝓝 (1:ℝ)) := by
    have h := (tendsto_const_nhds (x := (9:ℝ))).div hden (by norm_num)
    have hfun : ((fun x : ℝ => (9:ℝ)) / fun x : ℝ => 9 + 14/x) =
        (fun x : ℝ => (9:ℝ)/(9 + 14/x)) := by
      funext x; rfl
    rw [hfun] at h
    simpa using h
  have hsq : Tendsto (fun x : ℝ => (wF x)^2) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ hquot
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [wF_sq x hx]
    field_simp
    ring
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt ((wF x)^2)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1:ℝ)).comp hsq
    simpa only [Function.comp_def, Real.sqrt_one] using h
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hnn : 0 ≤ wF x := by
    unfold wF; positivity
  exact Real.sqrt_sq hnn

private lemma P21_top : Tendsto (fun x : ℝ => P21 (wF x)) atTop (𝓝 (P21 1)) :=
  (P21_continuous.tendsto (1:ℝ)).comp wF_top

private lemma FF_top : Tendsto FF atTop (𝓝 1) := by
  unfold FF
  have h := P21_top.const_mul GR36
  convert h using 1
  rw [GR36_eq]
  have hp1 : P21 1 = (2048:ℝ)/2909907 := by unfold P21; norm_num
  rw [hp1]
  norm_num

private lemma fPDF_9_14_nonneg (x : ℝ) : 0 ≤ fPDFReal 9 14 x := by
  by_cases hx : 0 < x
  · rw [fPDF_9_14_simpl x hx]
    have hGR : 0 ≤ GR36 := by rw [GR36_eq]; norm_num
    positivity
  · unfold fPDFReal
    rw [if_neg hx]

private lemma fPDF_integrableOn_Ioi :
    IntegrableOn (fPDFReal 9 14) (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := FF) (g' := fun x => fPDFReal 9 14 x)
    (a := 0) (l := 1) FF_continuousWithinAt_zero ?_ ?_ FF_top
  · intro x hx
    exact FF_hasDerivAt x hx
  · intro x hx
    exact fPDF_9_14_nonneg x

private lemma fPDF_integral_Ioi :
    ∫ x in Set.Ioi (0:ℝ), fPDFReal 9 14 x = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g := FF) (g' := fun x => fPDFReal 9 14 x)
    (a := 0) (l := 1) FF_continuousWithinAt_zero
    (fun x hx => FF_hasDerivAt x hx) (fun x hx => fPDF_9_14_nonneg x) FF_top
  rw [FF_zero] at h
  simpa using h

private lemma fPDF_integral_univ :
    ∫ x : ℝ, fPDFReal 9 14 x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
    (f := fun x : ℝ => fPDFReal 9 14 x) (fun x hx => by
      unfold fPDFReal
      exact if_neg hx)]
  exact fPDF_integral_Ioi

private lemma fPDF_integrableOn_Iic_zero :
    IntegrableOn (fPDFReal 9 14) (Set.Iic (0:ℝ)) (volume : Measure ℝ) := by
  have hzero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Set.Iic (0:ℝ)) (volume : Measure ℝ) :=
    (integrable_zero ℝ ℝ (volume : Measure ℝ)).integrableOn
  refine hzero.congr_fun ?_ measurableSet_Iic
  intro x hx
  have hxle : x ≤ 0 := Set.mem_Iic.mp hx
  unfold fPDFReal
  rw [if_neg (not_lt.mpr hxle)]

private lemma fPDF_integrable : Integrable (fPDFReal 9 14) (volume : Measure ℝ) := by
  have h := fPDF_integrableOn_Iic_zero.union fPDF_integrableOn_Ioi
  rw [Set.Iic_union_Ioi] at h
  exact integrableOn_univ.mp h

private instance fMeasure_9_14_prob : IsProbabilityMeasure (fMeasure 9 14) := by
  constructor
  unfold fMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] fPDFReal 9 14 := ae_of_all _ fPDF_9_14_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal fPDF_integrable hnn]
  rw [fPDF_integral_univ]
  simp

private lemma measurable_fPDF_9_14 : Measurable (fPDFReal 9 14) := by
  unfold fPDFReal
  apply Measurable.ite measurableSet_Ioi
  · fun_prop
  · exact measurable_const

private lemma cdf_fMeasure_eq_FF (x : ℝ) (hx : 0 < x) :
    cdf (fMeasure 9 14) x = FF x := by
  have hprob : IsProbabilityMeasure (fMeasure 9 14) := fMeasure_9_14_prob
  rw [cdf_eq_real]
  unfold fMeasure
  rw [withDensity_real_apply_eq_integral
        (μ := (volume : Measure ℝ))
        (f := fun y : ℝ => ENNReal.ofReal (fPDFReal 9 14 y))
        (s := Set.Iic x)
        measurable_fPDF_9_14.ennreal_ofReal.aemeasurable
        (by filter_upwards with y hy; exact ENNReal.ofReal_lt_top)
        measurableSet_Iic.nullMeasurableSet]
  rw [show (∫ y in Set.Iic x, (ENNReal.ofReal (fPDFReal 9 14 y)).toReal ∂(volume : Measure ℝ)) =
      ∫ y in Set.Iic x, fPDFReal 9 14 y ∂(volume : Measure ℝ) from by
    apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    exact ENNReal.toReal_ofReal (fPDF_9_14_nonneg y)]
  have hsplit : (∫ y in Set.Iic x, fPDFReal 9 14 y ∂(volume : Measure ℝ)) =
      ∫ y in Set.Ioc (0:ℝ) x, fPDFReal 9 14 y ∂(volume : Measure ℝ) := by
    have hzero : (∫ y in Set.Iic (0:ℝ), fPDFReal 9 14 y ∂(volume : Measure ℝ)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      have hy0 : y ≤ 0 := Set.mem_Iic.mp hy
      unfold fPDFReal
      rw [if_neg (not_lt.mpr hy0)]
    have hdisj : Disjoint (Set.Iic (0:ℝ)) (Set.Ioc (0:ℝ) x) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [Set.mem_Iic.mp hy1, (Set.mem_Ioc.mp hy2).1]
    have hunion : Set.Iic (0:ℝ) ∪ Set.Ioc (0:ℝ) x = Set.Iic x :=
      Set.Iic_union_Ioc_eq_Iic hx.le
    rw [← hunion]
    rw [setIntegral_union hdisj measurableSet_Ioc fPDF_integrableOn_Iic_zero
      (fPDF_integrableOn_Ioi.mono_set Set.Ioc_subset_Ioi_self)]
    rw [hzero, zero_add]
  rw [hsplit]
  have hcont : ContinuousOn FF (Set.Icc (0:ℝ) x) := by
    intro y hy
    rcases eq_or_lt_of_le (Set.mem_Icc.mp hy).1 with rfl | hypos
    · exact FF_continuousWithinAt_zero.mono Set.Icc_subset_Ici_self
    · exact (FF_hasDerivAt y hypos).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo (0:ℝ) x, HasDerivAt FF (fPDFReal 9 14 y) y := by
    intro y hy; exact FF_hasDerivAt y hy.1
  have hint : IntervalIntegrable (fPDFReal 9 14) volume (0:ℝ) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      (fPDF_integrableOn_Ioi.mono_set Set.Ioc_subset_Ioi_self)
  have hftc : ∫ y in (0:ℝ)..x, fPDFReal 9 14 y = FF x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint
    rw [FF_zero] at h
    simpa using h
  rw [← intervalIntegral.integral_of_le hx.le]
  exact hftc

private lemma P21_monotoneOn : MonotoneOn P21 (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
  · exact P21_continuous.continuousOn
  · intro x hx
    exact (P21_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(P21_hasDerivAt x).deriv]
    have hxint : x ∈ Set.Ioo (0:ℝ) 1 := by simpa using hx
    have hx0 : 0 ≤ x := hxint.1.le
    have hx1 : x^2 ≤ 1 := by nlinarith [hxint.1, hxint.2, sq_nonneg x]
    have h1 : 0 ≤ 1 - x^2 := sub_nonneg.mpr hx1
    have h2 : 0 ≤ x^8 := by positivity
    have h3 : 0 ≤ (1 - x^2)^6 := by positivity
    positivity

private lemma P21_seven_tenths : P21 ((7:ℝ)/10) =
    (110987674811061496374367 : ℝ) / 207850500000000000000000000 := by
  unfold P21
  norm_num

private lemma P21_three_quarters : P21 ((3:ℝ)/4) =
    (441223837560477 : ℝ) / 710994796054839296 := by
  unfold P21
  norm_num

private lemma wF_three_halves_props :
    wF ((3:ℝ)/2) ∈ Set.Icc (0:ℝ) 1 ∧ (7:ℝ)/10 < wF ((3:ℝ)/2) ∧
      wF ((3:ℝ)/2) < (3:ℝ)/4 := by
  have hnn : 0 ≤ wF ((3:ℝ)/2) := by unfold wF; positivity
  have hsq : (wF ((3:ℝ)/2))^2 = (27:ℝ)/55 := by
    rw [wF_sq ((3:ℝ)/2) (by norm_num)]
    norm_num
  have hlo : (7:ℝ)/10 < wF ((3:ℝ)/2) := by
    rw [← (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 7/10) hnn)]
    rw [hsq]
    norm_num
  have hhi : wF ((3:ℝ)/2) < (3:ℝ)/4 := by
    rw [← (sq_lt_sq₀ hnn (by norm_num : (0:ℝ) ≤ 3/4))]
    rw [hsq]
    norm_num
  exact ⟨⟨hnn, le_trans hhi.le (by norm_num)⟩, hlo, hhi⟩

private lemma cdf_fMeasure_three_halves_gt :
    (1:ℝ)/40 < cdf (fMeasure 9 14) ((3:ℝ)/2) := by
  rw [cdf_fMeasure_eq_FF ((3:ℝ)/2) (by norm_num)]
  unfold FF
  have hprops := wF_three_halves_props
  have hmem : wF ((3:ℝ)/2) ∈ Set.Icc (0:ℝ) 1 := hprops.1
  have hlo : (7:ℝ)/10 < wF ((3:ℝ)/2) := hprops.2.1
  have h7mem : ((7:ℝ)/10) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hmono := P21_monotoneOn h7mem hmem hlo.le
  have hGRpos : 0 < GR36 := by rw [GR36_eq]; norm_num
  have hmul : GR36 * P21 ((7:ℝ)/10) ≤ GR36 * P21 (wF ((3:ℝ)/2)) :=
    mul_le_mul_of_nonneg_left hmono hGRpos.le
  have hbase : (1:ℝ)/40 < GR36 * P21 ((7:ℝ)/10) := by
    rw [GR36_eq, P21_seven_tenths]
    norm_num
  exact lt_of_lt_of_le hbase hmul

private lemma cdf_fMeasure_three_halves_lt :
    cdf (fMeasure 9 14) ((3:ℝ)/2) < (39:ℝ)/40 := by
  rw [cdf_fMeasure_eq_FF ((3:ℝ)/2) (by norm_num)]
  unfold FF
  have hprops := wF_three_halves_props
  have hmem : wF ((3:ℝ)/2) ∈ Set.Icc (0:ℝ) 1 := hprops.1
  have hhi : wF ((3:ℝ)/2) < (3:ℝ)/4 := hprops.2.2
  have h3mem : ((3:ℝ)/4) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hmono := P21_monotoneOn hmem h3mem hhi.le
  have hGRpos : 0 < GR36 := by rw [GR36_eq]; norm_num
  have hmul : GR36 * P21 (wF ((3:ℝ)/2)) ≤ GR36 * P21 ((3:ℝ)/4) :=
    mul_le_mul_of_nonneg_left hmono hGRpos.le
  have hbound : GR36 * P21 ((3:ℝ)/4) < (39:ℝ)/40 := by
    rw [GR36_eq, P21_three_quarters]
    norm_num
  exact lt_of_le_of_lt hmul hbound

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

private instance fMeasure_nullSingleton : NullSingletonClass (fMeasure 9 14) := by
  unfold fMeasure
  exact nullSingletonClass_withDensity _

private lemma fMeasure_cdf_continuous : Continuous (cdf (fMeasure 9 14)) := by
  have : IsProbabilityMeasure (fMeasure 9 14) := fMeasure_9_14_prob
  exact continuous_cdf_of_nullSingletonClass (fMeasure 9 14)

private lemma isQuantile_cdfQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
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

theorem p3_6 : p3_6_stmt := by
  intro Ω _ P hP X Y μ1 μ2 σ1 σ2 ω0 hσ1 hσ2 hsample hpivot hH0 hmeanX hvarX hmeanY hvarY
  let fStat : Ω → ℝ := fun ω => fStatistic36 (sampleVariance X ω) (sampleVariance Y ω)
  let qLow := cdfQuantile (fMeasure 9 14) (alpha36 / 2)
  let qHigh := cdfQuantile (fMeasure 9 14) (1 - alpha36 / 2)
  change IsQuantile (fMeasure 9 14) (alpha36 / 2) qLow ∧
    IsQuantile (fMeasure 9 14) (1 - alpha36 / 2) qHigh ∧
    P.real {ω : Ω | fStat ω < qLow ∨ qHigh < fStat ω} = (1 : ℝ) / 20 ∧
    fStat ω0 = (3 : ℝ) / 2 ∧
    fTestNotRejectTwoSided (fStat ω0) qLow qHigh
  haveI : IsProbabilityMeasure (fMeasure 9 14) := fMeasure_9_14_prob
  have hp0 : (0:ℝ) < alpha36 / 2 := by norm_num [alpha36]
  have hp1 : alpha36 / 2 < (1:ℝ) := by norm_num [alpha36]
  have hp0' : (0:ℝ) < 1 - alpha36 / 2 := by norm_num [alpha36]
  have hp1' : 1 - alpha36 / 2 < (1:ℝ) := by norm_num [alpha36]
  have hqLowQ : IsQuantile (fMeasure 9 14) (alpha36 / 2) qLow := by
    simpa [IsQuantile, cdfQuantile, qLow] using
      isQuantile_cdfQuantile (fMeasure 9 14) fMeasure_cdf_continuous hp0 hp1
  have hqHighQ : IsQuantile (fMeasure 9 14) (1 - alpha36 / 2) qHigh := by
    simpa [IsQuantile, cdfQuantile, qHigh] using
      isQuantile_cdfQuantile (fMeasure 9 14) fMeasure_cdf_continuous hp0' hp1'
  have hqLow_cdf : cdf (fMeasure 9 14) qLow = (1:ℝ)/40 := by
    have h := hqLowQ
    change cdf (fMeasure 9 14) qLow = alpha36 / 2 at h
    rw [h]
    norm_num [alpha36]
  have hqHigh_cdf : cdf (fMeasure 9 14) qHigh = (39:ℝ)/40 := by
    have h := hqHighQ
    change cdf (fMeasure 9 14) qHigh = 1 - alpha36 / 2 at h
    rw [h]
    norm_num [alpha36]
  have hstat : fStat ω0 = (3:ℝ)/2 := by
    dsimp [fStat, fStatistic36]
    rw [hvarX, hvarY]
  have hqLow_lt : qLow < (3:ℝ)/2 := by
    by_contra hle
    have hle' : (3:ℝ)/2 ≤ qLow := le_of_not_gt hle
    have hmono : cdf (fMeasure 9 14) ((3:ℝ)/2) ≤ cdf (fMeasure 9 14) qLow :=
      monotone_cdf (fMeasure 9 14) hle'
    rw [hqLow_cdf] at hmono
    linarith [cdf_fMeasure_three_halves_gt]
  have hqHigh_gt : (3:ℝ)/2 < qHigh := by
    by_contra hle
    have hle' : qHigh ≤ (3:ℝ)/2 := le_of_not_gt hle
    have hmono : cdf (fMeasure 9 14) qHigh ≤ cdf (fMeasure 9 14) ((3:ℝ)/2) :=
      monotone_cdf (fMeasure 9 14) hle'
    rw [hqHigh_cdf] at hmono
    linarith [cdf_fMeasure_three_halves_lt]
  have hq_le : qLow ≤ qHigh := (lt_trans hqLow_lt hqHigh_gt).le
  have hlaw_fStat : HasLaw fStat (fMeasure 9 14) P := by
    have hpiv : HasLaw (fPivot36 σ1 σ2 X Y) (fMeasure 9 14) P := by
      unfold HasFStatisticLaw at hpivot
      norm_num at hpivot
      exact hpivot
    have heq : fPivot36 σ1 σ2 X Y = fStat := by
      funext ω
      dsimp [fPivot36, fStat, fStatistic36]
      have hσ1sq : σ1 ^ 2 ≠ 0 := (sq_pos_of_pos hσ1).ne'
      have hσ_eq : σ1 ^ 2 = σ2 ^ 2 := hH0
      rw [← hσ_eq, div_div_div_cancel_right₀ hσ1sq]
    simpa [heq] using hpiv
  have hrej_prob : P.real {ω : Ω | fStat ω < qLow ∨ qHigh < fStat ω} = (1 : ℝ) / 20 := by
    have hset_eq : {y : ℝ | y < qLow ∨ qHigh < y} = (Set.Icc qLow qHigh)ᶜ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    have hmeas_set : MeasurableSet {y : ℝ | y < qLow ∨ qHigh < y} := by
      rw [hset_eq]
      exact measurableSet_Icc.compl
    have hlaw_eq : P.real {ω : Ω | fStat ω < qLow ∨ qHigh < fStat ω} =
        (fMeasure 9 14).real {y : ℝ | y < qLow ∨ qHigh < y} := by
      simpa using hlaw_fStat.measureReal_eq (p := fun y : ℝ => y < qLow ∨ qHigh < y) hmeas_set
    rw [hlaw_eq, hset_eq, probReal_compl_eq_one_sub measurableSet_Icc]
    rw [measureReal_Icc_eq_cdf_sub (fMeasure 9 14) fMeasure_cdf_continuous hq_le]
    rw [hqLow_cdf, hqHigh_cdf]
    norm_num
  have hnot : fTestNotRejectTwoSided (fStat ω0) qLow qHigh := by
    unfold fTestNotRejectTwoSided
    rw [hstat]
    exact ⟨hqLow_lt, hqHigh_gt⟩
  exact ⟨hqLowQ, hqHighQ, hrej_prob, hstat, hnot⟩


end

end awesome_exams.ma212.final.y2021_fall.p3_6
