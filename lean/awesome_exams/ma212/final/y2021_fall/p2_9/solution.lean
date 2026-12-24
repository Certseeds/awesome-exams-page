module

public import awesome_exams.ma212.final.y2021_fall.p2_9.statement -- shake: keep
import Mathlib.Probability.CentralLimitTheorem -- shake: keep
import Mathlib.Tactic.Lemma -- shake: keep
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup -- shake: keep

set_option linter.style.header false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p2_9

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

public section

private lemma integrableOn_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.exp (-(r * x))) (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := r)
    (by norm_num) one_pos hr
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [Real.rpow_zero, Real.rpow_one]

private lemma integrableOn_x_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(r * x))) (Set.Ioi (0 : ℝ))
      (volume : Measure ℝ) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := r)
    (by norm_num) one_pos hr
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

private lemma integrableOn_sq_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(r * x))) (Set.Ioi (0 : ℝ))
      (volume : Measure ℝ) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := r)
    (by norm_num) one_pos hr
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp [hx2, Real.rpow_one]

private lemma integral_Ioi_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) ∂(volume : Measure ℝ)) = 1 / r := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := r) zero_lt_one hr
  simpa using h

private lemma integral_Ioi_x_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(r * x)) ∂(volume : Measure ℝ)) =
      (1 / r) ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two] using h

private lemma integral_Ioi_sq_exp_neg_mul (r : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(r * x)) ∂(volume : Measure ℝ)) =
      (1 / r) ^ 3 * 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := r) (by norm_num) hr
  have hgamma : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num
  simpa [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hgamma] using h

private lemma gammaPDFReal_one_eq (r x : ℝ) :
    gammaPDFReal 1 r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  unfold gammaPDFReal
  split_ifs with hx
  · rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one, Real.Gamma_one]
    ring
  · rfl

private lemma integral_expMeasure_eq (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ x : ℝ, f x ∂(expMeasure r) =
      ∫ x in Set.Ioi (0 : ℝ), f x * (r * Real.exp (-(r * x))) := by
  unfold expMeasure gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 r x))
    (measurable_gammaPDFReal 1 r).ennreal_ofReal
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have hnonneg : ∀ x : ℝ, 0 ≤ gammaPDFReal 1 r x :=
    fun x => gammaPDFReal_nonneg zero_lt_one hr x
  have hpt : (fun x : ℝ => (ENNReal.ofReal (gammaPDFReal 1 r x)).toReal • f x) =
      fun x : ℝ => f x * gammaPDFReal 1 r x := by
    funext x
    rw [ENNReal.toReal_ofReal (hnonneg x), smul_eq_mul, mul_comm]
  rw [hpt]
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hsupp : (∫ x : ℝ, f x * gammaPDFReal 1 r x) =
      (∫ x in Set.Ioi (0 : ℝ), f x * gammaPDFReal 1 r x) := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hae_ne] with x hx hmem
    have hxle : x ≤ 0 := by
      by_contra h
      exact hmem (Set.mem_Ioi.mpr (lt_of_not_ge h))
    have hxlt : x < 0 := lt_of_le_of_ne hxle hx
    rw [gammaPDFReal_one_eq]
    have hnot : ¬ 0 ≤ x := not_le.mpr hxlt
    simp [hnot]
  rw [hsupp]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hxpos : 0 < x := Set.mem_Ioi.mp hx
  rw [gammaPDFReal_one_eq]
  simp [hxpos.le]

private lemma integral_expMeasure_affine_W :
    (∫ x : ℝ, (x - 2) / 2 ∂(expRateHalf)) = 0 := by
  have hcont : Measurable (fun x : ℝ => (x - 2) / 2) := by fun_prop
  unfold expRateHalf
  rw [integral_expMeasure_eq (1 / 2) (by norm_num) _ hcont]
  have hint1 : IntegrableOn (fun x : ℝ => x * Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    integrableOn_x_exp_neg_mul (1 / 2) (by norm_num)
  have hint0 : IntegrableOn (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    integrableOn_exp_neg_mul (1 / 2) (by norm_num)
  calc
    (∫ x in Set.Ioi (0 : ℝ),
        ((x - 2) / 2) * ((1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * x)))) =
        (∫ x in Set.Ioi (0 : ℝ),
          (1 / 4 : ℝ) * (x * Real.exp (-((1 / 2 : ℝ) * x))) -
            (1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * x))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        ring
    _ = (1 / 4 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-((1 / 2 : ℝ) * x))) -
          (1 / 2 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) * x))) := by
        rw [integral_sub (hint1.const_mul (1 / 4 : ℝ)) (hint0.const_mul (1 / 2 : ℝ)),
          integral_const_mul, integral_const_mul]
    _ = 0 := by
        rw [integral_Ioi_x_exp_neg_mul (1 / 2) (by norm_num),
          integral_Ioi_exp_neg_mul (1 / 2) (by norm_num)]
        norm_num

private lemma integral_expMeasure_W_sq :
    (∫ x : ℝ, ((x - 2) / 2) ^ 2 ∂(expRateHalf)) = 1 := by
  have hcont : Measurable (fun x : ℝ => ((x - 2) / 2) ^ 2) := by fun_prop
  unfold expRateHalf
  rw [integral_expMeasure_eq (1 / 2) (by norm_num) _ hcont]
  have hint2 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    integrableOn_sq_exp_neg_mul (1 / 2) (by norm_num)
  have hint1 : IntegrableOn (fun x : ℝ => x * Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    integrableOn_x_exp_neg_mul (1 / 2) (by norm_num)
  have hint0 : IntegrableOn (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) (volume : Measure ℝ) :=
    integrableOn_exp_neg_mul (1 / 2) (by norm_num)
  calc
    (∫ x in Set.Ioi (0 : ℝ),
        ((x - 2) / 2) ^ 2 * ((1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * x)))) =
        (∫ x in Set.Ioi (0 : ℝ),
          (1 / 8 : ℝ) * (x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x))) -
            (1 / 2 : ℝ) * (x * Real.exp (-((1 / 2 : ℝ) * x))) +
            (1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * x))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        ring
    _ = ((1 / 8 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x))) -
          (1 / 2 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-((1 / 2 : ℝ) * x)))) +
          (1 / 2 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) * x))) := by
        rw [integral_add]
        · rw [integral_sub (hint2.const_mul (1 / 8 : ℝ)) (hint1.const_mul (1 / 2 : ℝ)),
            integral_const_mul, integral_const_mul, integral_const_mul]
        · exact (hint2.const_mul (1 / 8 : ℝ)).sub (hint1.const_mul (1 / 2 : ℝ))
        · exact hint0.const_mul (1 / 2 : ℝ)
    _ = 1 := by
        rw [integral_Ioi_sq_exp_neg_mul (1 / 2) (by norm_num),
          integral_Ioi_x_exp_neg_mul (1 / 2) (by norm_num),
          integral_Ioi_exp_neg_mul (1 / 2) (by norm_num)]
        norm_num

theorem p2_9 : p2_9_stmt := by
  intro Ω _ P hP Ω' _ P' hP' X Y hIndep hLaw hY
  let W : ℕ → Ω → ℝ := fun i ω => (X i ω - 2) / 2
  have hW0_int : ∫ ω, W 0 ω ∂P = 0 := by
    have hcont : Continuous (fun x : ℝ => (x - 2) / 2) := by fun_prop
    have hcomp : (∫ ω, (X 0 ω - 2) / 2 ∂P) =
        (∫ x : ℝ, (x - 2) / 2 ∂(expRateHalf)) := by
      simpa [Function.comp_def] using
        (hLaw 0).integral_comp (f := fun x : ℝ => (x - 2) / 2)
          hcont.measurable.aestronglyMeasurable
    dsimp [W]
    rw [hcomp]
    exact integral_expMeasure_affine_W
  have hW0sq_int : ∫ ω, (W 0 ω) ^ 2 ∂P = 1 := by
    have hcont : Continuous (fun x : ℝ => ((x - 2) / 2) ^ 2) := by fun_prop
    have hcomp : (∫ ω, ((X 0 ω - 2) / 2) ^ 2 ∂P) =
        (∫ x : ℝ, ((x - 2) / 2) ^ 2 ∂(expRateHalf)) := by
      simpa [Function.comp_def] using
        (hLaw 0).integral_comp (f := fun x : ℝ => ((x - 2) / 2) ^ 2)
          hcont.measurable.aestronglyMeasurable
    dsimp [W]
    rw [hcomp]
    exact integral_expMeasure_W_sq
  have hcontW : Continuous (fun x : ℝ => (x - 2) / 2) := by fun_prop
  have hW0_aemeas : AEMeasurable (W 0) P := by
    dsimp [W]
    exact hcontW.measurable.comp_aemeasurable (hLaw 0).aemeasurable
  have hW0_aestrong : AEStronglyMeasurable (W 0) P := hW0_aemeas.aestronglyMeasurable
  have hW0sq_integrable : Integrable (fun ω : Ω => (W 0 ω) ^ 2) P := by
    by_contra h
    have hzero := integral_undef h
    linarith
  have hW0_memLp : MemLp (W 0) 2 P := by
    rw [memLp_two_iff_integrable_sq hW0_aestrong]
    exact hW0sq_integrable
  have hW0_var : variance (W 0) P = 1 := by
    have h := variance_of_integral_eq_zero (μ := P) (X := W 0) hW0_aemeas hW0_int
    rw [h, hW0sq_int]
  have hW0_var_nn : (variance (W 0) P).toNNReal = 1 := by
    rw [hW0_var]
    norm_num
  have hY' : HasLaw Y (gaussianReal 0 (variance (W 0) P).toNNReal) P' := by
    rw [hW0_var_nn]
    simpa using hY
  have hindepW : iIndepFun W P := by
    have h := hIndep.comp (fun (_ : ℕ) (x : ℝ) => (x - 2) / 2)
      (fun _ => by fun_prop)
    simpa [W, Function.comp_def] using h
  have hidentW : ∀ i : ℕ, IdentDistrib (W i) (W 0) P P := by
    intro i
    have h : IdentDistrib (X i) (X 0) P P := (hLaw i).identDistrib (hLaw 0)
    have h2 := h.comp (u := fun x : ℝ => (x - 2) / 2) (by fun_prop)
    simpa [W, Function.comp_def] using h2
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := W) hY'
    hW0_memLp hindepW hidentW
  have hfun : (fun (n : ℕ) (ω : Ω) =>
      ((Real.sqrt (n : ℝ))⁻¹ / 2) *
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * 2)) =
      (fun (n : ℕ) (ω : Ω) =>
        (Real.sqrt (n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, W k ω - (n : ℝ) * ∫ x : Ω, W 0 x ∂P)) := by
    funext n ω
    rw [hW0_int, mul_zero, sub_zero]
    dsimp [W]
    have hsum : (∑ k ∈ Finset.range n, (X k ω - 2) / 2) =
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const]
      simp [Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    ring
  rw [hfun]
  exact hCLT

end

end awesome_exams.ma212.final.y2021_fall.p2_9
