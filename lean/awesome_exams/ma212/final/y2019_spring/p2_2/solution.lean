module

public import awesome_exams.ma212.final.y2019_spring.p2_2.statement
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.unnecessarySimpa false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p2_2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

public section

private lemma norm_sq_toLp (n : ℕ) (ω : Fin n → ℝ) :
    ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin n))‖ ^ 2 = sumSquares n ω := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold sumSquares
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Real.norm_eq_abs, sq_abs]

private noncomputable def radialConst (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2)

private noncomputable def radialFn (n : ℕ) (y : ℝ) : ℝ :=
  radialConst n * Real.exp (-(y ^ 2) / 2)

private noncomputable def radialDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (radialFn n ‖x‖)

private noncomputable def gaussVol (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (radialDensity n)

private lemma radialConst_pos (n : ℕ) : 0 < radialConst n := by
  unfold radialConst
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma radialFn_nonneg (n : ℕ) (y : ℝ) : 0 ≤ radialFn n y := by
  unfold radialFn
  exact mul_nonneg (radialConst_pos n).le (Real.exp_pos _).le

private lemma radialFn_continuous (n : ℕ) : Continuous (radialFn n) := by
  unfold radialFn
  fun_prop

private lemma radialDensity_measurable (n : ℕ) : Measurable (radialDensity n) := by
  unfold radialDensity
  exact ENNReal.measurable_ofReal.comp
    ((radialFn_continuous n).measurable.comp continuous_norm.measurable)

private lemma radialDensity_lt_top (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDensity n x < ⊤ := by
  unfold radialDensity
  exact ENNReal.ofReal_lt_top

private lemma radialDensity_toReal (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (radialDensity n x).toReal = radialFn n ‖x‖ := by
  unfold radialDensity
  exact ENNReal.toReal_ofReal (radialFn_nonneg n ‖x‖)

private lemma measurable_toLp (n : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  simpa [MeasurableEquiv.coe_toLp] using
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable

private lemma finrank_euclidean_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

private lemma volume_unitBall_real (n : ℕ) [Nonempty (Fin n)] :
    (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hpos : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    apply div_nonneg
    · positivity
    · exact (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + 1)).le
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hpos]

private lemma integrableOn_radial_pow (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun y : ℝ => y ^ (n - 1) * radialFn n y) (Set.Ioi (0 : ℝ)) volume := by
  have hbase : IntegrableOn
      (fun y : ℝ => y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
    have hraw := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (2 : ℝ)) (s := (n : ℝ) - 1) (b := (1 / 2 : ℝ))
      (by have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          linarith)
      (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using hraw
  have hconst : IntegrableOn
      (fun y : ℝ => radialConst n * (y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2))))
      (Set.Ioi (0 : ℝ)) volume := by
    change Integrable
      (fun y : ℝ => radialConst n * (y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2))))
      (volume.restrict (Set.Ioi (0 : ℝ)))
    change Integrable
      (fun y : ℝ => y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2)))
      (volume.restrict (Set.Ioi (0 : ℝ))) at hbase
    exact Integrable.const_mul hbase (radialConst n)
  refine hconst.congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hypos : 0 < y := hy
  have hpow : y ^ (n - 1) = y ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast y (n - 1)]
    congr 1
    exact Nat.cast_pred hn
  dsimp only
  have hexp : -(y ^ 2) / 2 = -((1 / 2 : ℝ) * y ^ 2) := by ring
  unfold radialFn
  rw [hpow, hexp]
  ring

private lemma integrable_radialFn_norm (n : ℕ) (hn : 0 < n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => radialFn n ‖x‖)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := radialFn n)]
  have hrank := finrank_euclidean_fin n
  rw [hrank]
  simpa [smul_eq_mul] using integrableOn_radial_pow n hn

private lemma integral_radial_pow (n : ℕ) (hn : 0 < n) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • radialFn n y =
      radialConst n * ((1 / 2 : ℝ) ^ (-(n : ℝ) / 2) * (1 / 2) *
        Real.Gamma ((n : ℝ) / 2)) := by
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • radialFn n y =
      ∫ y in Set.Ioi (0 : ℝ),
        radialConst n * (y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro y hy
    dsimp only
    rw [smul_eq_mul]
    have hpow : y ^ (n - 1) = y ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast y (n - 1)]
      congr 1
      exact Nat.cast_pred hn
    have hexp : -(y ^ 2) / 2 = -((1 / 2 : ℝ) * y ^ 2) := by ring
    unfold radialFn
    rw [hpow, hexp]
    ring
  rw [hcongr]
  rw [integral_const_mul]
  have hval : ∫ y in Set.Ioi (0 : ℝ),
      y ^ ((n : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y ^ 2))
      = (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) * (1 / 2) * Real.Gamma ((n : ℝ) / 2) := by
    have hraw := integral_rpow_mul_exp_neg_mul_rpow
      (p := (2 : ℝ)) (q := (n : ℝ) - 1) (b := (1 / 2 : ℝ))
      (by norm_num)
      (by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith)
      (by norm_num)
    simpa [Real.rpow_two, sub_add_cancel] using hraw
  rw [hval]

private lemma sqrt_pi_pow_eq (n : ℕ) :
    Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) n]
  rw [← Real.rpow_mul (Real.pi_pos.le) (1 / 2 : ℝ) (n : ℝ)]
  congr 1
  ring

private lemma radialConst_mul_half_rpow (n : ℕ) :
    radialConst n * (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) = Real.pi ^ (-(n : ℝ) / 2) := by
  unfold radialConst
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  rw [← Real.mul_rpow h2pi hhalf]
  congr 1
  ring

private lemma normalization_identity (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *
      (radialConst n * ((1 / 2 : ℝ) ^ (-(n : ℝ) / 2) * (1 / 2) *
        Real.Gamma ((n : ℝ) / 2))) = 1 := by
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hGpos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := ne_of_gt hGpos
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    have h := Real.Gamma_add_one (s := (n : ℝ) / 2)
      (by exact (div_pos hnRpos (by norm_num : (0 : ℝ) < 2)).ne')
    simpa [add_comm] using h
  have hcH : radialConst n * (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) =
      Real.pi ^ (-(n : ℝ) / 2) := radialConst_mul_half_rpow n
  have hpi : Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]
    rw [show -(n : ℝ) / 2 + (n : ℝ) / 2 = (0 : ℝ) by ring, Real.rpow_zero]
  rw [sqrt_pi_pow_eq n, hG]
  have hfac : (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (by exact (div_pos hnRpos (by norm_num : (0 : ℝ) < 2)).ne') hGne
  field_simp [hfac, hGne, hnR]
  ring_nf
  rw [show (1 / 2 : ℝ) ^ ((n : ℝ) * (-1 / 2)) = (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) by
    congr 1
    ring]
  rw [mul_assoc, hcH]
  rw [show Real.pi ^ ((n : ℝ) * (1 / 2)) = Real.pi ^ ((n : ℝ) / 2) by
    congr 1
    ring]
  rw [mul_comm, hpi]

private lemma integral_radialFn_norm (n : ℕ) (hn : 0 < n) :
    ∫ x : EuclideanSpace ℝ (Fin n), radialFn n ‖x‖ ∂volume = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hrank := finrank_euclidean_fin n
  rw [MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := radialFn n)]
  rw [hrank]
  rw [integral_radial_pow n hn]
  rw [nsmul_eq_mul, smul_eq_mul]
  rw [volume_unitBall_real n]
  simpa [mul_assoc] using normalization_identity n hn

private lemma gaussVol_isProbability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (gaussVol n) where
  measure_univ := by
    unfold gaussVol
    rw [withDensity_apply _ MeasurableSet.univ]
    rw [setLIntegral_univ]
    have hnn : 0 ≤ᵐ[volume] (fun x : EuclideanSpace ℝ (Fin n) => radialFn n ‖x‖) :=
      Filter.Eventually.of_forall (fun x : EuclideanSpace ℝ (Fin n) => radialFn_nonneg n ‖x‖)
    have hint := integrable_radialFn_norm n hn
    have hlin : ∫⁻ x : EuclideanSpace ℝ (Fin n), radialDensity n x ∂volume =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), radialFn n ‖x‖ ∂volume) := by
      unfold radialDensity
      exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    rw [hlin, integral_radialFn_norm n hn, ENNReal.ofReal_one]

private lemma radialDensity_char_integrand (n : ℕ)
    (x t : EuclideanSpace ℝ (Fin n)) :
    (radialDensity n x).toReal • Complex.exp (↑(inner ℝ x t) * Complex.I)
      = (radialConst n : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (↑‖x‖) ^ 2 + Complex.I * ↑(inner ℝ t x)) := by
  rw [radialDensity_toReal, Complex.real_smul]
  unfold radialFn
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  have hinner : inner ℝ t x = inner ℝ x t := real_inner_comm x t
  have hexp : Complex.exp
        (((-(‖x‖ ^ 2) / 2 : ℝ) : ℂ) + (↑(inner ℝ x t) : ℂ) * Complex.I)
      = Complex.exp
        (-(1 / 2 : ℂ) * (↑‖x‖) ^ 2 + Complex.I * ↑(inner ℝ t x)) := by
    refine congrArg Complex.exp ?_
    rw [hinner]
    have hc1 : (((-(‖x‖ ^ 2) / 2 : ℝ) : ℂ)) = -(1 / 2 : ℂ) * (↑‖x‖) ^ 2 := by
      rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
      norm_num
      ring
    rw [hc1]
    ring
  rw [mul_assoc, ← Complex.exp_add, hexp]

private lemma radial_gaussian_fourier_coeff (n : ℕ) :
    (radialConst n : ℂ) * ((↑Real.pi / (1 / 2 : ℂ)) ^ ((n : ℂ) / 2)) = 1 := by
  have hbase : (↑Real.pi / (1 / 2 : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by
    have hpi : ((Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := rfl
    norm_num
    push_cast
    ring
  have hc : (radialConst n : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)) ^ (((-(n : ℝ) / 2) : ℝ) : ℂ) := by
    unfold radialConst
    exact Complex.ofReal_cpow (by positivity) (-(n : ℝ) / 2)
  rw [hbase, hc]
  have hBne : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have hsum : (((-(n : ℝ) / 2) : ℝ) : ℂ) + ((n : ℂ) / 2) = 0 := by
    push_cast
    ring
  rw [← Complex.cpow_add _ _ hBne, hsum, Complex.cpow_zero]

private lemma charFun_gaussVol_eq (n : ℕ) (hn : 0 < n)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun (gaussVol n) t = Complex.exp (-(↑‖t‖) ^ 2 / 2) := by
  rw [charFun_apply]
  unfold gaussVol
  have hmeas := radialDensity_measurable n
  have hlt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      radialDensity n x < ⊤ :=
    Filter.Eventually.of_forall (radialDensity_lt_top n)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) =>
        (radialDensity n x).toReal • Complex.exp (↑(inner ℝ x t) * Complex.I))
      = fun x : EuclideanSpace ℝ (Fin n) =>
        (radialConst n : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (↑‖x‖) ^ 2 + Complex.I * ↑(inner ℝ t x)) := by
    funext x
    exact radialDensity_char_integrand n x t
  rw [hcongr]
  rw [integral_const_mul]
  have hgf := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (1 / 2 : ℂ)) (V := EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) Complex.I t
  rw [hgf]
  simp only [finrank_euclidean_fin n, Fintype.card_fin]
  rw [← mul_assoc]
  rw [radial_gaussian_fourier_coeff n]
  rw [one_mul]
  congr 1
  rw [Complex.I_sq]
  norm_num

private lemma stdGaussian_eq_gaussVol (n : ℕ) (hn : 0 < n) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) = gaussVol n := by
  haveI : IsProbabilityMeasure (gaussVol n) := gaussVol_isProbability n hn
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussVol_eq n hn t]
  exact ProbabilityTheory.charFun_stdGaussian t

private lemma radialConst_mul_pi_rpow (n : ℕ) :
    radialConst n * Real.pi ^ ((n : ℝ) / 2) = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) := by
  unfold radialConst
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le]
  rw [mul_assoc]
  have hpi : Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]
    rw [show -(n : ℝ) / 2 + (n : ℝ) / 2 = (0 : ℝ) by ring, Real.rpow_zero]
  rw [hpi, mul_one]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def radialKernel (n : ℕ) (s : ℝ) : ℝ :=
  (radialConst n / 2) * s ^ ((n : ℝ) / 2 - 1) * Real.exp (-s / 2)

private lemma radial_pow_change_pointwise (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • radialKernel n (x ^ (2 : ℝ))
      = x ^ (n - 1 : ℕ) • radialFn n x := by
  rw [smul_eq_mul, smul_eq_mul]
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow_nat : x ^ (n - 1 : ℕ) = x ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast x (n - 1)]
    congr 1
    exact Nat.cast_pred hn
  have hpow_core : (x ^ 2) ^ ((n : ℝ) / 2 - 1) = x ^ ((n : ℝ) - 2) := by
    rw [← hx2]
    rw [← Real.rpow_mul hx.le (2 : ℝ) ((n : ℝ) / 2 - 1)]
    congr 1
    ring
  have hprod_pow : x * x ^ ((n : ℝ) - 2) = x ^ ((n : ℝ) - 1) := by
    calc x * x ^ ((n : ℝ) - 2) = x ^ ((n : ℝ) - 2) * x := by rw [mul_comm]
      _ = x ^ ((n : ℝ) - 2 + 1) := (Real.rpow_add_one hx.ne' _).symm
      _ = x ^ ((n : ℝ) - 1) := by
        congr 1
        ring
  unfold radialKernel radialFn
  rw [hx2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num
  rw [hpow_core, hpow_nat]
  calc
    (2 * x) * (radialConst n / 2 * x ^ ((n : ℝ) - 2) * Real.exp (-(x ^ 2) / 2))
      = radialConst n * (x * x ^ ((n : ℝ) - 2)) * Real.exp (-(x ^ 2) / 2) := by ring
    _ = radialConst n * x ^ ((n : ℝ) - 1) * Real.exp (-(x ^ 2) / 2) := by rw [hprod_pow]
    _ = x ^ ((n : ℝ) - 1) * (radialConst n * Real.exp (-(x ^ 2) / 2)) := by ring

private lemma integral_radial_pow_indicator (n : ℕ) (hn : 0 < n)
    (T : Set ℝ) (hT : MeasurableSet T) [DecidablePred (· ∈ T)] :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • (if y ^ 2 ∈ T then radialFn n y else 0)
      = ∫ s in Set.Ioi (0 : ℝ), if s ∈ T then radialKernel n s else 0 := by
  let g : ℝ → ℝ := fun s => if s ∈ T then radialKernel n s else 0
  have hcomp := integral_comp_rpow_Ioi (g := g) (p := (2 : ℝ)) (by norm_num)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) • (if x ^ 2 ∈ T then radialFn n x else 0)
      = ∫ x in Set.Ioi (0 : ℝ),
        (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
          (if x ^ (2 : ℝ) ∈ T then radialKernel n (x ^ (2 : ℝ)) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    dsimp only
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hx2]
    by_cases hxT : x ^ 2 ∈ T
    · simpa [hxT, hx2] using (radial_pow_change_pointwise n hn x hx).symm
    · simp [hxT]
  calc ∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) • (if x ^ 2 ∈ T then radialFn n x else 0)
      = ∫ x in Set.Ioi (0 : ℝ),
          (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
            (if x ^ (2 : ℝ) ∈ T then radialKernel n (x ^ (2 : ℝ)) else 0) := hcongr
    _ = ∫ s in Set.Ioi (0 : ℝ), if s ∈ T then radialKernel n s else 0 := by
          exact hcomp

private lemma radialCoeff_identity (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *
      (radialConst n / 2)
      = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hGpos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := ne_of_gt hGpos
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    have h := Real.Gamma_add_one (s := (n : ℝ) / 2)
      (by exact (div_pos hnRpos (by norm_num : (0 : ℝ) < 2)).ne')
    simpa [add_comm] using h
  rw [sqrt_pi_pow_eq n, hG]
  have hfac : (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (by exact (div_pos hnRpos (by norm_num : (0 : ℝ) < 2)).ne') hGne
  field_simp [hfac, hGne, hnR]
  ring_nf
  rw [mul_comm]
  rw [show Real.pi ^ ((n : ℝ) * (1 / 2)) = Real.pi ^ ((n : ℝ) / 2) by
    congr 1
    ring]
  rw [radialConst_mul_pi_rpow n]
  rw [show (1 / 2 : ℝ) ^ ((n : ℝ) * (1 / 2)) = (1 / 2 : ℝ) ^ ((n : ℝ) / 2) by
    congr 1
    ring]

private lemma gammaPDFReal_of_neg' (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x < 0) :
    ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) x = 0 := by
  unfold ProbabilityTheory.gammaPDFReal
  rw [if_neg (not_le.mpr hx)]

private lemma gammaPDFReal_integral_T_eq_Ioi (n : ℕ) (hn : 0 < n)
    (T : Set ℝ) (hT : MeasurableSet T) [DecidablePred (· ∈ T)] :
    ∫ s in T, ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s
      = ∫ s in Set.Ioi (0 : ℝ),
          if s ∈ T then ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s else 0 := by
  let g : ℝ → ℝ := ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2)
  have hIoi : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have h_ind_ae : T.indicator g =ᵐ[volume] (T ∩ Set.Ioi (0 : ℝ)).indicator g := by
    filter_upwards [Measure.ae_ne (μ := volume) (0 : ℝ)] with x hx0
    by_cases hxT : x ∈ T
    · by_cases hxpos : 0 < x
      · have hmem : x ∈ T ∩ Set.Ioi (0 : ℝ) := ⟨hxT, hxpos⟩
        rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hmem]
      · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
        have hnot : x ∉ T ∩ Set.Ioi (0 : ℝ) := fun h => hxpos h.2
        rw [Set.indicator_of_mem hxT, Set.indicator_of_notMem hnot]
        exact gammaPDFReal_of_neg' n hn x hxneg
    · have hnot : x ∉ T ∩ Set.Ioi (0 : ℝ) := fun h => hxT h.1
      rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hnot]
  have h_if : (fun s : ℝ => if s ∈ T then g s else 0) = T.indicator g := by
    funext s
    simp only [Set.indicator_apply]
  calc ∫ s in T, g s
      = ∫ s : ℝ, T.indicator g s := (integral_indicator (f := g) (s := T) hT).symm
    _ = ∫ s : ℝ, (T ∩ Set.Ioi (0 : ℝ)).indicator g s := integral_congr_ae h_ind_ae
    _ = ∫ s in T ∩ Set.Ioi (0 : ℝ), g s :=
        integral_indicator (f := g) (s := T ∩ Set.Ioi (0 : ℝ)) (hT.inter hIoi)
    _ = ∫ s in Set.Ioi (0 : ℝ), T.indicator g s := by
        symm
        simpa [Set.inter_comm] using
          (setIntegral_indicator (f := g) (s := Set.Ioi (0 : ℝ)) (t := T) hT)
    _ = ∫ s in Set.Ioi (0 : ℝ), if s ∈ T then g s else 0 := by rw [h_if]

private lemma gammaMeasure_real_apply (n : ℕ) (hn : 0 < n)
    (T : Set ℝ) (hT : MeasurableSet T) [DecidablePred (· ∈ T)] :
    (ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2)).real T
      = ∫ s in T, ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s := by
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hr : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hmeas : Measurable (ProbabilityTheory.gammaPDF ((n : ℝ) / 2) (1 / 2)) := by
    unfold ProbabilityTheory.gammaPDF
    exact ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal ((n : ℝ) / 2) (1 / 2))
  unfold ProbabilityTheory.gammaMeasure
  rw [withDensity_real_apply_eq_integral (μ := volume)
    (f := ProbabilityTheory.gammaPDF ((n : ℝ) / 2) (1 / 2)) (s := T)
    hmeas.aemeasurable
    (Filter.Eventually.of_forall (fun x _ => ENNReal.ofReal_lt_top))
    hT.nullMeasurableSet]
  refine setIntegral_congr_fun hT ?_
  intro x hx
  unfold ProbabilityTheory.gammaPDF
  exact ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg ha hr x)

private lemma gammaPDFReal_eq_of_pos (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s =
      (1 / 2 : ℝ) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        s ^ ((n : ℝ) / 2 - 1) * Real.exp (-s / 2) := by
  unfold ProbabilityTheory.gammaPDFReal
  rw [if_pos hs.le]
  congr 1
  have hexp : -((1 / 2 : ℝ) * s) = -s / 2 := by ring
  rw [hexp]

private lemma gaussVol_real_preimage (n : ℕ) (hn : 0 < n)
    (T : Set ℝ) (hT : MeasurableSet T) [DecidablePred (· ∈ T)] :
    (gaussVol n).real {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 ∈ T}
      = ∫ s in T, ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := {x | ‖x‖ ^ 2 ∈ T}
  have hSmeas : MeasurableSet S := by
    apply hT.preimage
    fun_prop
  let f : ℝ → ℝ := fun y => if y ^ 2 ∈ T then radialFn n y else 0
  let J : ℝ := ∫ s in Set.Ioi (0 : ℝ),
    if s ∈ T then s ^ ((n : ℝ) / 2 - 1) * Real.exp (-s / 2) else 0
  have hdensity_real : (gaussVol n).real S = ∫ x in S, radialFn n ‖x‖ := by
    unfold gaussVol
    rw [withDensity_real_apply_eq_integral (μ := (volume : Measure E))
      (f := radialDensity n) (s := S)
      (radialDensity_measurable n).aemeasurable
      (Filter.Eventually.of_forall (fun x _ => radialDensity_lt_top n x))
      hSmeas.nullMeasurableSet]
    refine setIntegral_congr_fun hSmeas ?_
    intro x hx
    exact radialDensity_toReal n x
  have hstep1 : ∫ x in S, radialFn n ‖x‖ = ∫ x : E, f ‖x‖ := by
    rw [← integral_indicator (f := fun y : E => radialFn n ‖y‖) (s := S) hSmeas]
    have hfun : (fun x : E =>
        S.indicator (fun y : E => radialFn n ‖y‖) x) = fun x : E => f ‖x‖ := by
      funext x
      by_cases hx : x ∈ S
      · have hnorm : (‖x‖) ^ 2 ∈ T := by simpa [S] using hx
        rw [Set.indicator_of_mem hx]
        unfold f
        rw [if_pos hnorm]
      · have hnorm : ¬ ((‖x‖) ^ 2 ∈ T) := by simpa [S] using hx
        rw [Set.indicator_of_notMem hx]
        unfold f
        rw [if_neg hnorm]
    rw [hfun]
  have hkernelpull : ∫ s in Set.Ioi (0 : ℝ),
        (if s ∈ T then radialKernel n s else 0) = (radialConst n / 2) * J := by
    have hcongr : Set.EqOn (fun s : ℝ => if s ∈ T then radialKernel n s else 0)
        (fun s : ℝ => (radialConst n / 2) *
          (if s ∈ T then s ^ ((n : ℝ) / 2 - 1) * Real.exp (-s / 2) else 0))
        (Set.Ioi (0 : ℝ)) := by
      intro s hs
      dsimp only
      have hspos : 0 < s := hs
      by_cases hsT : s ∈ T
      · simp only [if_pos hsT]
        unfold radialKernel
        ring
      · simp only [if_neg hsT]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    rw [integral_const_mul]
  have hgammaIoi : ∫ s in Set.Ioi (0 : ℝ),
        (if s ∈ T then ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s else 0)
      = ((1 / 2 : ℝ) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * J := by
    let C : ℝ := (1 / 2 : ℝ) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
    have hcongr : Set.EqOn
        (fun s : ℝ =>
          if s ∈ T then ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s else 0)
        (fun s : ℝ => C *
          (if s ∈ T then s ^ ((n : ℝ) / 2 - 1) * Real.exp (-s / 2) else 0))
        (Set.Ioi (0 : ℝ)) := by
      intro s hs
      dsimp only
      have hspos : 0 < s := hs
      by_cases hsT : s ∈ T
      · rw [if_pos hsT, if_pos hsT]
        rw [gammaPDFReal_eq_of_pos n hn s hspos]
        unfold C
        ring
      · rw [if_neg hsT, if_neg hsT]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    rw [integral_const_mul]
  calc (gaussVol n).real S
      = ∫ x in S, radialFn n ‖x‖ := hdensity_real
    _ = ∫ x : E, f ‖x‖ := hstep1
    _ = n • (volume.real (Metric.ball (0 : E) 1)) •
          ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • f y := by
          rw [MeasureTheory.integral_fun_norm_addHaar
            (μ := (volume : Measure E)) (f := f)]
          rw [finrank_euclidean_fin n]
    _ = n • (volume.real (Metric.ball (0 : E) 1)) •
          ((radialConst n / 2) * J) := by
          have h1 := integral_radial_pow_indicator n hn T hT
          dsimp only [f]
          rw [h1, hkernelpull]
    _ = (((n : ℝ) * (Real.sqrt Real.pi ^ n /
            Real.Gamma ((n : ℝ) / 2 + 1))) * (radialConst n / 2)) * J := by
          rw [volume_unitBall_real n]
          simp only [nsmul_eq_mul, smul_eq_mul]
          ring
    _ = ((1 / 2 : ℝ) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * J := by
          rw [radialCoeff_identity n hn]
    _ = ∫ s in Set.Ioi (0 : ℝ),
          (if s ∈ T then ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s else 0) :=
          hgammaIoi.symm
    _ = ∫ s in T, ProbabilityTheory.gammaPDFReal ((n : ℝ) / 2) (1 / 2) s :=
          (gammaPDFReal_integral_T_eq_Ioi n hn T hT).symm

private lemma stdGaussian_map_norm_sq (n : ℕ) (hn : 0 < n) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      = ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2) := by
  haveI hgprob : IsProbabilityMeasure (gaussVol n) := gaussVol_isProbability n hn
  rw [stdGaussian_eq_gaussVol n hn]
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := by
    fun_prop
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hr : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  haveI hgammaprob : IsProbabilityMeasure
      (ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  apply Measure.ext
  intro T hT
  classical
  have hreal_eq :
      (Measure.map (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) (gaussVol n)).real T
        = (ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2)).real T := by
    rw [map_measureReal_apply hnorm_meas hT]
    rw [gammaMeasure_real_apply n hn T hT]
    exact gaussVol_real_preimage n hn T hT
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (by simpa [measureReal_def] using hreal_eq)

private lemma integral_sq_standardGaussian :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) = 1 := by
  have hmem : MemLp (id : ℝ → ℝ) (2 : ℝ≥0∞)
      (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal
      (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (p := (2 : ℝ≥0))
  have hvar := ProbabilityTheory.variance_eq_sub (μ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0))
    (X := id) hmem
  have hv : ProbabilityTheory.variance id
      (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) = 1 := by
    simpa using ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hi : ∫ x : ℝ, x ∂(ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  rw [hv] at hvar
  simp only [id_eq, Pi.pow_apply] at hvar
  rw [hi] at hvar
  norm_num at hvar
  linarith

private lemma integral_sumSquares_sampleLaw (n : ℕ) (hn : 0 < n) :
    ∫ ω : Fin n → ℝ, sumSquares n ω ∂(sampleLaw02 n) = (n : ℝ) := by
  let μ : Fin n → Measure ℝ := fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have h_int_sq (i : Fin n) :
      ∫ ω : Fin n → ℝ, (ω i) ^ 2 ∂(sampleLaw02 n) = 1 := by
    show ∫ ω : Fin n → ℝ, (ω i) ^ 2 ∂(Measure.pi μ) = 1
    rw [MeasureTheory.integral_comp_eval
      (μ := μ) (i := i) (f := fun x : ℝ => x ^ 2)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (μ i))]
    exact integral_sq_standardGaussian
  have h_int_sq_int (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => (ω i) ^ 2) (sampleLaw02 n) := by
    show Integrable (fun ω : Fin n → ℝ => (fun x : ℝ => x ^ 2) (ω i)) (Measure.pi μ)
    have hsq_int : Integrable (fun x : ℝ => x ^ 2)
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
      have hmem2 : MemLp (id : ℝ → ℝ) (2 : ℝ≥0∞)
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
        simpa using ProbabilityTheory.memLp_id_gaussianReal
          (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (p := (2 : ℝ≥0))
      have hint_norm : Integrable (fun x : ℝ => ‖(id : ℝ → ℝ) x‖ ^ 2)
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
        (memLp_two_iff_integrable_sq_norm
          (μ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0))
          (f := id) aestronglyMeasurable_id).mp hmem2
      simpa [Real.norm_eq_abs, sq_abs] using hint_norm
    exact MeasureTheory.integrable_comp_eval (μ := μ) (i := i) hsq_int
  unfold sumSquares
  rw [MeasureTheory.integral_finsetSum Finset.univ]
  · simp only [h_int_sq]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro i hi
    exact h_int_sq_int i

private lemma sampleLaw_map_sumSquares (n : ℕ) (hn : 0 < n) :
    Measure.map (sumSquares n) (sampleLaw02 n) = chiSquareMeasure n := by
  let E := EuclideanSpace ℝ (Fin n)
  let toLp : (Fin n → ℝ) → E := WithLp.toLp 2
  let normSq : E → ℝ := fun x => ‖x‖ ^ 2
  have htoLp_meas : Measurable toLp := measurable_toLp n
  have hnorm_meas : Measurable normSq := by
    apply continuous_norm.pow 2 |>.measurable
  have hmap_toLp : Measure.map toLp (sampleLaw02 n) =
      ProbabilityTheory.stdGaussian E := by
    unfold sampleLaw02
    have h := ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n)
    simpa [toLp, E] using h
  have hcomp : sumSquares n = normSq ∘ toLp := by
    funext ω
    exact (norm_sq_toLp n ω).symm
  calc Measure.map (sumSquares n) (sampleLaw02 n)
      = Measure.map (normSq ∘ toLp) (sampleLaw02 n) := by rw [hcomp]
    _ = Measure.map normSq (Measure.map toLp (sampleLaw02 n)) :=
        (Measure.map_map hnorm_meas htoLp_meas).symm
    _ = Measure.map normSq (ProbabilityTheory.stdGaussian E) := by rw [hmap_toLp]
    _ = ProbabilityTheory.gammaMeasure ((n : ℝ) / 2) (1 / 2) :=
        stdGaussian_map_norm_sq n hn
    _ = chiSquareMeasure n := rfl

theorem p2_2 : p2_2_stmt := by
  intro n hn
  exact ⟨sampleLaw_map_sumSquares n hn, integral_sumSquares_sampleLaw n hn⟩

end

end awesome_exams.ma212.final.y2019_spring.p2_2
