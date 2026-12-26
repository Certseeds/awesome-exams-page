module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.sampling

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

@[expose] public section

/-!
# MA212 正态抽样分布共享定理库

本模块在纯 Mathlib v4.36.0 下无条件证明经典正态抽样分布定理（无需任何外部抽样前提）：

1. 标准正态乘积测度 `normalPi n` 的显式联合密度及正交矩阵不变性；
2. 显式 Helmert 正交矩阵与 Cochran 分解：对任意 `n ≥ 1`（样本容量 `n + 1 ≥ 2`）、
   `μ : ℝ`、`0 < v : ℝ≥0`，标准化均值与标准化样本方差相互独立，且分别服从
   `N(0, 1)` 与 `χ²(n)`，同时样本方差几乎处处严格为正；
3. `Z ~ N(0, 1) ⇒ Z² ~ gammaMeasure (1/2) (1/2)` 与 Gamma 同速率卷积定理，
   从而独立标准正态平方和精确服从 `gammaMeasure (n / 2) (1 / 2)`；
4. Student-$t$ 比值分布定理（含 `IsProbabilityMeasure`）；
5. Fisher-$F$ 比值分布定理（含 `IsProbabilityMeasure`）。
-/

/-- 容量为 `n` 的独立同分布标准正态乘积测度。 -/
noncomputable def normalPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

public instance isProbabilityMeasure_normalPi (n : ℕ) : IsProbabilityMeasure (normalPi n) := by
  unfold normalPi
  infer_instance

public instance sFinite_normalPi (n : ℕ) : SFinite (normalPi n) := by
  unfold normalPi
  infer_instance

/-- 自由度 `ν` 的 Student-$t$ 密度函数。 -/
noncomputable def tPDF (ν x : ℝ) : ℝ :=
  if 0 < ν then
    (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
      Real.rpow (1 + x ^ 2 / ν) (-(ν + 1) / 2)
  else 0

/-- 自由度 `ν` 的 Student-$t$ 测度。 -/
noncomputable def tMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (tPDF ν x))

/-- 自由度 `(d1, d2)` 的 Fisher-$F$ 密度函数。 -/
noncomputable def fPDF (d1 d2 x : ℝ) : ℝ :=
  if 0 < d1 ∧ 0 < d2 ∧ 0 < x then
    (Real.Gamma ((d1 + d2) / 2) / (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2))) *
      Real.rpow (d1 / d2) (d1 / 2) *
      Real.rpow x (d1 / 2 - 1) *
      Real.rpow (1 + (d1 / d2) * x) (-(d1 + d2) / 2)
  else 0

/-- 自由度 `(d1, d2)` 的 Fisher-$F$ 测度。 -/
noncomputable def fMeasure (d1 d2 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fPDF d1 d2 x))

/-- 样本均值 `(1/n) * ∑ x_i`。 -/
noncomputable def sampleMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- 无偏样本方差 `(1/(n-1)) * ∑ (x_i - x̄)^2`。 -/
noncomputable def sampleVar (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - sampleMean n x) ^ 2) / ((n : ℝ) - 1)

@[fun_prop]
public lemma measurable_sampleMean (n : ℕ) : Measurable (sampleMean n) := by
  unfold sampleMean
  fun_prop

@[fun_prop]
public lemma measurable_sampleVar (n : ℕ) : Measurable (sampleVar n) := by
  unfold sampleVar
  fun_prop

/-- 自由度 `n` 的 `χ²` 测度：`gammaMeasure (n/2) (1/2)`。 -/
noncomputable def chiSq (ν : ℝ) : Measure ℝ :=
  gammaMeasure (ν / 2) (1 / 2)

end

/-! ### Part 1: 显式 Gamma / Gaussian 核与 1D 换元辅助 -/

private lemma abs_det_smul_id {a : ℝ} (ha : 0 < a) :
    |(a • ContinuousLinearMap.id ℝ ℝ).det| = a := by
  rw [ContinuousLinearMap.det]
  change |LinearMap.det (a • (LinearMap.id (R := ℝ) (M := ℝ)))| = a
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one, abs_of_pos ha]

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  unfold gaussianPDFReal
  simp [sub_zero, mul_one]

private lemma lintegral_Ioi_rpow_mul_exp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (s - 1) * Real.exp (-r * x)) =
      ENNReal.ofReal (Real.Gamma s / r ^ s) := by
  have hint_std : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun x _ => mul_comm _ _) measurableSet_Ioi
  have hval : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x) = Real.Gamma s / r ^ s := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (0 : ℝ) hr
    simp only [mul_zero] at hsub
    have hgam : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) = Real.Gamma s := by
      rw [Real.Gamma_eq_integral hs]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring_nf
    rw [hgam] at hsub
    have hcongr : ∫ x in Ioi (0 : ℝ), (r * x) ^ (s - 1) * Real.exp (-(r * x)) =
        r ^ (s - 1) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.mul_rpow hr.le hx.le]
      ring_nf
    rw [hcongr] at hsub
    have hrpow_pos : 0 < r ^ s := Real.rpow_pos_of_pos hr s
    have hrm1_pos : 0 < r ^ (s - 1) := Real.rpow_pos_of_pos hr (s - 1)
    have hr_rel : r * r ^ (s - 1) = r ^ s := by
      calc r * r ^ (s - 1) = r ^ (1 : ℝ) * r ^ (s - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + (s - 1)) := (Real.rpow_add hr _ _).symm
        _ = r ^ s := by ring_nf
    have : r⁻¹ * (r ^ (s - 1) * r) = r ^ (s - 1) := by field_simp [hr.ne']
    have hstep : r ^ (s - 1) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x) =
        r⁻¹ * Real.Gamma s := by
      simpa [smul_eq_mul] using hsub
    have : r ^ s * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x) = Real.Gamma s := by
      calc r ^ s * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x)
          = r * (r ^ (s - 1) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-r * x)) := by
            rw [← mul_assoc, hr_rel]
        _ = r * (r⁻¹ * Real.Gamma s) := by rw [hstep]
        _ = Real.Gamma s := by field_simp [hr.ne']
    exact eq_div_of_mul_eq hrpow_pos.ne' (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (s - 1) * Real.exp (-r * x)) (Ioi 0) volume := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) 0 hr).mpr (by simpa using hint_std)
    have hscale : IntegrableOn (fun x : ℝ => (r ^ (s - 1))⁻¹ *
        ((r * x) ^ (s - 1) * Real.exp (-(r * x)))) (Ioi 0) volume := h.const_mul _
    refine hscale.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.mul_rpow hr.le hx.le]
    have hne : r ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (s - 1)).ne'
    field_simp [hne]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ => x ^ (s - 1) * Real.exp (-r * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

/-! ### Part 2: `Z ~ N(0,1) ⇒ Z² ~ χ²(1)` 与 Gamma 卷积 -/

private lemma gammaPDFReal_eq_of_pos {a r x : ℝ} (hx : 0 < x) :
    gammaPDFReal a r x = (r ^ a / Real.Gamma a) * (x ^ (a - 1) * Real.exp (-r * x)) := by
  unfold gammaPDFReal
  rw [ite_eq_left hx.le]
  ring_nf

private lemma gammaMeasure_eq_Ioi (a r : ℝ) :
    gammaMeasure a r = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF a r) := by
  ext s hs
  unfold gammaMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hdiff : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    exact ⟨fun hx => (lt_or_ge 0 x).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (s ∩ Ioi 0) (s ∩ Iic 0) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact not_lt_of_ge h2.2 h1.2
  have hzero : ∫⁻ x in s ∩ Iic 0, gammaPDF a r x = 0 := by
    have hsplit : s ∩ Iic 0 = (s ∩ Iio 0) ∪ (s ∩ {0}) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio,
        Set.mem_singleton_iff, le_iff_lt_or_eq]
      tauto
    have hd_io : Disjoint (s ∩ Iio 0) (s ∩ {0}) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2.ne h2.2
    rw [hsplit, lintegral_union (hs.inter (measurableSet_singleton 0)) hd_io]
    have h1 : ∫⁻ x in s ∩ Iio 0, gammaPDF a r x = 0 := by
      have : ∀ x ∈ s ∩ Iio 0, gammaPDF a r x = 0 := fun x hx => by
        simp [gammaPDF, gammaPDFReal, not_le.mpr hx.2]
      rw [setLIntegral_congr_fun (hs.inter measurableSet_Iio) this, lintegral_zero]
    have h2 : ∫⁻ x in s ∩ {0}, gammaPDF a r x = 0 := by
      refine setLIntegral_measure_zero _ _ ?_
      exact measure_mono_null Set.inter_subset_right Real.volume_singleton
    rw [h1, h2, add_zero]
  conv_lhs => rw [hdiff]
  rw [lintegral_union (hs.inter measurableSet_Iic) hdisj, hzero, add_zero]

public theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    withDensity_apply _ (hs.preimage (by fun_prop)),
    gammaMeasure_eq_Ioi, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hsplit : (fun x : ℝ => x ^ 2) ⁻¹' s =
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0) ∪
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Iio 0) ∪
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ {0}) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hmeas_pre : MeasurableSet ((fun x : ℝ => x ^ 2) ⁻¹' s) := hs.preimage (by fun_prop)
  have hzero : ∫⁻ x in ((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ {0}, gaussianPDF 0 1 x = 0 :=
    setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_right Real.volume_singleton)
  have hneg_eq : ∫⁻ x in ((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Iio 0, gaussianPDF 0 1 x =
      ∫⁻ x in ((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0, gaussianPDF 0 1 x := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0) =
        ((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Iio 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, neg_sq]
      exact and_congr_right fun _ => neg_pos
    have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (gaussianPDF 0 1) (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0)
    have h2 : ∫⁻ x in (fun x : ℝ => -x) ⁻¹' (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0),
        gaussianPDF 0 1 x =
        ∫⁻ x in (fun x : ℝ => -x) ⁻¹' (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0),
        gaussianPDF 0 1 (-x) :=
      setLIntegral_congr_fun ((hmeas_pre.inter measurableSet_Ioi).preimage measurable_neg)
        fun x _ => by simp [gaussianPDF, gaussianPDFReal]
    rw [← hpre]
    exact h2.trans h1
  have hd1 : Disjoint
      ((((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0) ∪ (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Iio 0))
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ {0}) := by
    rw [Set.disjoint_left]
    rintro x (h1 | h1) h2
    · exact h1.2.ne' h2.2
    · exact h1.2.ne h2.2
  have hd2 : Disjoint
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0)
      (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Iio 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2 h2.2
  rw [hsplit,
    lintegral_union (hmeas_pre.inter (measurableSet_singleton 0)) hd1,
    lintegral_union (hmeas_pre.inter measurableSet_Iio) hd2,
    hzero, add_zero, hneg_eq, ← two_mul]
  -- Change of variables u = x^2 on (0, ∞)
  have himg : (fun x : ℝ => x ^ 2) '' (((fun x : ℝ => x ^ 2) ⁻¹' s) ∩ Ioi 0) = s ∩ Ioi 0 := by
    ext u
    constructor
    · rintro ⟨x, ⟨hx, hxpos⟩, rfl⟩
      exact ⟨hx, sq_pos_of_pos hxpos⟩
    · rintro ⟨hu, hupos⟩
      refine ⟨Real.sqrt u, ⟨?_, Real.sqrt_pos.mpr hupos⟩, Real.sq_sqrt hupos.le⟩
      simpa [Real.sq_sqrt hupos.le] using hu
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (hmeas_pre.inter (measurableSet_Ioi (a := (0 : ℝ)))) (f := fun x : ℝ => x ^ 2)
    (f' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
    (fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hf : (2 * x) • ContinuousLinearMap.id ℝ ℝ =
          ContinuousLinearMap.toSpanSingleton ℝ (2 * x) := by
        ext; simp [mul_comm]
      rw [hf]
      exact hd.hasFDerivAt.hasFDerivWithinAt)
    (fun x hx y hy hxy => by
      have h1 : x ^ 2 = y ^ 2 := hxy
      have hx0 : 0 < x := hx.2
      have hy0 : 0 < y := hy.2
      nlinarith)
    (gammaPDF (1 / 2) (1 / 2))
  rw [himg] at hchg
  rw [hchg, ← lintegral_const_mul (2 : ℝ≥0∞) (measurable_gaussianPDF 0 1)]
  refine setLIntegral_congr_fun (hmeas_pre.inter measurableSet_Ioi) fun x hx => ?_
  have hxpos : 0 < x := hx.2
  rw [abs_det_smul_id (by positivity : 0 < 2 * x)]
  change (2 : ℝ≥0∞) * ENNReal.ofReal (gaussianPDFReal 0 1 x) =
    ENNReal.ofReal (2 * x) * ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) (x ^ 2))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [gaussianPDFReal_std_eq, gammaPDFReal_eq_of_pos (sq_pos_of_pos hxpos),
    Real.Gamma_one_half_eq]
  have hsqrt_half : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  have hx_rpow : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) = x⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg x),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hxpos.le]
  rw [hsqrt_half, hx_rpow, Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs2, hspi, hxpos.ne']

private lemma real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at hc
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      Complex.ofReal (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) =
        ∫ t in Ioc (0 : ℝ) 1, (((t : ℝ) ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
      rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
        show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t0, ← Complex.ofReal_mul]
    exact hcongr.trans (integral_ofReal (f := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)))
  rw [hbeta] at hc
  have hre : Real.Gamma a * Real.Gamma b =
      Real.Gamma (a + b) * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    have := congrArg Complex.re hc
    simpa [Complex.mul_re] using this
  have hgpos : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  exact eq_div_of_mul_eq hgpos (by linarith)

public theorem gammaMeasure_conv {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gammaMeasure (a + b) r := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
  rw [gammaMeasure_eq_Ioi a r, gammaMeasure_eq_Ioi b r, gammaMeasure_eq_Ioi (a + b) r]
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  rw [show gammaPDF a r = fun x => ENNReal.ofReal (gammaPDFReal a r x) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDFReal a r).ennreal_ofReal
      (measurable_measure_prodMk_left (hs.preimage (by fun_prop)))]
  dsimp only [Pi.mul_apply]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF b r))
          (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s)) =
        ∫⁻ w in Ioi u, (s.indicator (gammaPDF b r ∘ fun z => z - u)) w := by
    intro u _
    rw [withDensity_apply _ (by measurability), Measure.restrict_restrict (by measurability)]
    have hmp : MeasurePreserving (fun v : ℝ => u + v) volume volume :=
      measurePreserving_add_left volume u
    have hpre : (fun v : ℝ => u + v) ⁻¹' (s ∩ Ioi u) =
        Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) ∩ Ioi 0 := by
      ext v
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
    have hsub := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft u).measurableEmbedding
      (fun w => gammaPDF b r (w - u)) (s ∩ Ioi u)
    rw [hpre] at hsub
    have hcongr : ∫⁻ v in Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) ∩ Ioi 0,
        gammaPDF b r v =
        ∫⁻ v in Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) ∩ Ioi 0,
        gammaPDF b r (u + v - u) :=
      setLIntegral_congr_fun ((hs.preimage (by fun_prop)).inter measurableSet_Ioi)
        fun v _ => by simp [add_sub_cancel_left]
    rw [hcongr, hsub, ← lintegral_indicator (hs.inter measurableSet_Ioi),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun w => ?_
    by_cases hws : w ∈ s <;> by_cases hwu : u < w
    · simp [hws, hwu]
    · simp [hws, hwu]
    · simp [hws, hwu]
    · simp [hws, hwu]
  have hswap :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r u) *
          ((volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF b r))
            (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s)) =
        ∫⁻ w in s ∩ Ioi 0,
          ∫⁻ u in Ioo (0 : ℝ) w, gammaPDF a r u * gammaPDF b r (w - u) := by
    calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r u) *
            ((volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF b r))
              (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s))
        = ∫⁻ u in Ioi (0 : ℝ), gammaPDF a r u *
            ∫⁻ w in Ioi u, (s.indicator (gammaPDF b r ∘ fun z => z - u)) w :=
          setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hinner u hu]; rfl
      _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
            (s.indicator (fun w =>
              if u < w then gammaPDF a r u * gammaPDF b r (w - u) else 0)) w := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hm_ind : Measurable (s.indicator (gammaPDF b r ∘ fun z : ℝ => z - u)) :=
            ((measurable_gammaPDFReal b r).ennreal_ofReal.comp
              (measurable_id.sub_const u)).indicator hs
          rw [← lintegral_const_mul _ hm_ind, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ s <;> by_cases hlt : u < w
          · simp [hw, hlt, lt_trans hu hlt]
          · simp [Set.indicator_apply, hw, hlt]
          · simp [Set.indicator_apply, hw, hlt]
          · simp [Set.indicator_apply, hw, hlt]
      _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            s.indicator (fun w =>
              if u < w then gammaPDF a r u * gammaPDF b r (w - u) else 0) w := by
          refine lintegral_lintegral_swap ?_
          have hm : Measurable (fun p : ℝ × ℝ =>
              s.indicator (fun w =>
                if p.1 < w then gammaPDF a r p.1 * gammaPDF b r (w - p.1) else 0) p.2) := by
            refine Measurable.indicator ?_ (hs.preimage measurable_snd)
            refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
              ?_ measurable_const
            exact ((measurable_gammaPDFReal a r).ennreal_ofReal.comp measurable_fst).mul
              ((measurable_gammaPDFReal b r).ennreal_ofReal.comp
                (measurable_snd.sub measurable_fst))
          exact hm.aemeasurable
      _ = ∫⁻ w in s ∩ Ioi 0,
            ∫⁻ u in Ioo (0 : ℝ) w, gammaPDF a r u * gammaPDF b r (w - u) := by
          rw [← lintegral_indicator (hs.inter measurableSet_Ioi),
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun w => ?_
          by_cases hws : w ∈ s <;> by_cases hw0 : 0 < w
          · have hmem : w ∈ s ∩ Ioi 0 := ⟨hws, hw0⟩
            have hmem0 : w ∈ Ioi (0 : ℝ) := hw0
            rw [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem,
              ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun u => ?_
            by_cases hu0 : 0 < u <;> by_cases huw : u < w
            · simp [hws, hu0, huw]
            · simp [hws, hu0, huw]
            · simp [hws, hu0, huw]
            · simp [hws, hu0, huw]
          · simp [hw0]
          · have hnmem : w ∉ s ∩ Ioi 0 := fun h => hws h.1
            have hmem0 : w ∈ Ioi (0 : ℝ) := hw0
            rw [Set.indicator_of_mem hmem0, Set.indicator_of_notMem hnmem]
            simp [hws]
          · simp [hw0]
  rw [hswap]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun w hw => ?_
  have hwpos : 0 < w := hw.2
  have hbeta_sub : ∫⁻ u in Ioo (0 : ℝ) w, gammaPDF a r u * gammaPDF b r (w - u) =
      ENNReal.ofReal w *
        ∫⁻ t in Ioo (0 : ℝ) 1, gammaPDF a r (w * t) * gammaPDF b r (w * (1 - t)) := by
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (f := fun t : ℝ => w * t)
      (f' := fun _ => w • ContinuousLinearMap.id ℝ ℝ)
      (fun t _ => by
        have hf : w • ContinuousLinearMap.id ℝ ℝ =
            ContinuousLinearMap.toSpanSingleton ℝ w := by ext; simp [mul_comm]
        rw [hf]
        simpa only [mul_one, id_eq] using
          ((hasDerivAt_id t).const_mul w).hasFDerivAt.hasFDerivWithinAt)
      (fun t1 _ t2 _ h => mul_left_cancel₀ hwpos.ne' h)
      (fun u => gammaPDF a r u * gammaPDF b r (w - u))
    have himg : (fun t : ℝ => w * t) '' Ioo (0 : ℝ) 1 = Ioo 0 w := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨mul_pos hwpos ht.1, by nlinarith [ht.2]⟩
      · intro hu
        exact ⟨u / w, ⟨div_pos hu.1 hwpos, (div_lt_one hwpos).mpr hu.2⟩,
          mul_div_cancel₀ u hwpos.ne'⟩
    rw [himg] at hchg
    rw [hchg, ← lintegral_const_mul _ (by
      exact ((measurable_gammaPDFReal a r).ennreal_ofReal.comp (by fun_prop)).mul
        ((measurable_gammaPDFReal b r).ennreal_ofReal.comp (by fun_prop)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [abs_det_smul_id hwpos, show w - w * t = w * (1 - t) by ring]
  rw [hbeta_sub]
  have hcongr_t : ∫⁻ t in Ioo (0 : ℝ) 1, gammaPDF a r (w * t) * gammaPDF b r (w * (1 - t)) =
      ENNReal.ofReal ((r ^ (a + b) / (Real.Gamma a * Real.Gamma b)) *
        w ^ (a + b - 2) * Real.exp (-r * w)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop : Measurable _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    change ENNReal.ofReal (gammaPDFReal a r (w * t)) *
        ENNReal.ofReal (gammaPDFReal b r (w * (1 - t))) = _
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr _),
      ← ENNReal.ofReal_mul (by
        have := Real.Gamma_pos_of_pos ha
        have := Real.Gamma_pos_of_pos hb
        positivity)]
    congr 1
    rw [gammaPDFReal_eq_of_pos (mul_pos hwpos ht0),
      gammaPDFReal_eq_of_pos (mul_pos hwpos h1t0),
      Real.mul_rpow hwpos.le ht0.le, Real.mul_rpow hwpos.le h1t0.le,
      Real.rpow_add hr a b]
    have hwp : w ^ (a - 1) * w ^ (b - 1) = w ^ (a + b - 2) := by
      rw [← Real.rpow_add hwpos]; congr 1; ring
    have hexp : Real.exp (-r * (w * t)) * Real.exp (-r * (w * (1 - t))) = Real.exp (-r * w) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (r ^ a / Real.Gamma a) * (w ^ (a - 1) * t ^ (a - 1) * Real.exp (-r * (w * t))) *
            ((r ^ b / Real.Gamma b) * (w ^ (b - 1) * (1 - t) ^ (b - 1) *
              Real.exp (-r * (w * (1 - t)))))
        = (r ^ a * r ^ b / (Real.Gamma a * Real.Gamma b)) *
            (w ^ (a - 1) * w ^ (b - 1)) *
            (Real.exp (-r * (w * t)) * Real.exp (-r * (w * (1 - t)))) *
            (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by ring
      _ = (r ^ a * r ^ b / (Real.Gamma a * Real.Gamma b)) *
            w ^ (a + b - 2) * Real.exp (-r * w) * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
          rw [hwp, hexp]
  rw [hcongr_t]
  have hbeta_val : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
    have hconv : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 := by
      have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
        (by simpa using ha) (by simpa using hb)
      have hre : IntervalIntegrable (fun t : ℝ =>
          ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re) volume 0 1 :=
        ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
      refine hre.congr fun t ht => ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
        show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow h1t, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hint_Ioo : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hconv
        |>.mono_set Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      real_beta_integral ha hb]
  rw [hbeta_val, ← mul_assoc, ← ENNReal.ofReal_mul hwpos.le,
    ← ENNReal.ofReal_mul (by
      have := Real.Gamma_pos_of_pos ha
      have := Real.Gamma_pos_of_pos hb
      positivity)]
  change _ = ENNReal.ofReal (gammaPDFReal (a + b) r w)
  congr 1
  rw [gammaPDFReal_eq_of_pos hwpos]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hgab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hwr : w * w ^ (a + b - 2) = w ^ (a + b - 1) := by
    calc w * w ^ (a + b - 2) = w ^ (1 : ℝ) * w ^ (a + b - 2) := by rw [Real.rpow_one]
      _ = w ^ (1 + (a + b - 2)) := (Real.rpow_add hwpos _ _).symm
      _ = w ^ (a + b - 1) := by congr 1; ring
  calc w * (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * w ^ (a + b - 2) * Real.exp (-r * w)) *
          (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))
      = (r ^ (a + b) / Real.Gamma (a + b)) *
          ((Real.Gamma a * Real.Gamma b) / (Real.Gamma a * Real.Gamma b)) *
          (w * w ^ (a + b - 2)) * Real.exp (-r * w) := by ring
    _ = r ^ (a + b) / Real.Gamma (a + b) * (w ^ (a + b - 1) * Real.exp (-r * w)) := by
        rw [div_self (mul_ne_zero hga hgb), hwr]; ring

public theorem normalPi_map_sum_sq :
    ∀ (n : ℕ), 1 ≤ n →
      (normalPi n).map (fun x : Fin n → ℝ => ∑ i : Fin n, (x i) ^ 2) =
        gammaMeasure ((n : ℝ) / 2) (1 / 2) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : (normalPi 1).map (fun x : Fin 1 → ℝ => ∑ i : Fin 1, (x i) ^ 2) =
          (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) := by
        have hproj : (normalPi 1).map (fun x : Fin 1 → ℝ => x 0) = gaussianReal 0 1 := by
          unfold normalPi
          exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
        calc (normalPi 1).map (fun x : Fin 1 → ℝ => ∑ i : Fin 1, (x i) ^ 2)
            = (normalPi 1).map ((fun z : ℝ => z ^ 2) ∘ fun x : Fin 1 → ℝ => x 0) := by
              congr 1; ext x; simp
          _ = ((normalPi 1).map (fun x : Fin 1 → ℝ => x 0)).map (fun z : ℝ => z ^ 2) :=
              (Measure.map_map (by fun_prop : Measurable fun z : ℝ => z ^ 2)
                (measurable_pi_apply (0 : Fin 1))).symm
          _ = (gaussianReal 0 1).map (fun z : ℝ => z ^ 2) := by rw [hproj]
      rw [h1, gaussianReal_map_sq]
      norm_num
    | succ m =>
      have hsplit : MeasurePreserving
          (fun x : Fin (m + 2) → ℝ => (x 0, fun j : Fin (m + 1) => x j.succ))
          (normalPi (m + 2)) ((gaussianReal 0 1).prod (normalPi (m + 1))) := by
        unfold normalPi
        have h := measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 2) => gaussianReal 0 1) 0
        exact h
      have hsum_eq : (fun x : Fin (m + 2) → ℝ => ∑ i : Fin (m + 2), (x i) ^ 2) =
          (fun p : ℝ × ℝ => p.1 + p.2) ∘
          (Prod.map (fun z : ℝ => z ^ 2)
            (fun y : Fin (m + 1) → ℝ => ∑ j : Fin (m + 1), (y j) ^ 2)) ∘
          (fun x : Fin (m + 2) → ℝ => (x 0, fun j : Fin (m + 1) => x j.succ)) := by
        ext x
        simp [Fin.sum_univ_succ]
      rw [hsum_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop), hsplit.map_eq,
        ← Measure.map_prod_map (gaussianReal 0 1) (normalPi (m + 1))
          (by fun_prop : Measurable fun z : ℝ => z ^ 2)
          (by fun_prop : Measurable fun y : Fin (m + 1) → ℝ => ∑ j, (y j) ^ 2),
        gaussianReal_map_sq, ih (Nat.succ_pos m),
        gammaMeasure_conv (by norm_num) (by positivity) (by norm_num)]
      congr 1
      push_cast
      ring

/-! ### Part 3: 标准正态乘积测度正交不变性与 Cochran 分解 -/

private lemma lintegral_pi_gaussianPDF_eq :
    ∀ (n : ℕ) (s : Fin n → Set ℝ), (∀ i, MeasurableSet (s i)) →
      ∫⁻ a in Set.univ.pi s, ∏ i : Fin n, gaussianPDF 0 1 (a i)
          ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∏ i : Fin n, (gaussianReal 0 1) (s i) := by
  intro n
  induction n with
  | zero =>
    intro s _
    simp
  | succ n ih =>
    intro s hs
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hpre : e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun j : Fin n => s j.succ)) = Set.univ.pi s := by
      ext x
      simp only [e, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      exact ⟨fun ⟨h0, hsucc⟩ i => Fin.cases h0 hsucc i, fun h => ⟨h 0, fun j => h j.succ⟩⟩
    have hstep := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) => gaussianPDF 0 1 p.1 * ∏ j : Fin n, gaussianPDF 0 1 (p.2 j))
      (s 0 ×ˢ Set.univ.pi (fun j : Fin n => s j.succ))
    have hrew : ∫⁻ a in Set.univ.pi s, ∏ i : Fin (n + 1), gaussianPDF 0 1 (a i)
          ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∫⁻ p in s 0 ×ˢ Set.univ.pi (fun j : Fin n => s j.succ),
          gaussianPDF 0 1 p.1 * ∏ j : Fin n, gaussianPDF 0 1 (p.2 j)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ => (volume : Measure ℝ))) := by
      rw [← hstep, hpre]
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi hs) fun a _ => ?_
      exact Fin.prod_univ_succ (fun i => gaussianPDF 0 1 (a i))
    rw [hrew, ← Measure.prod_restrict]
    have hprod_mul := lintegral_prod_mul
      (μ := (volume : Measure ℝ).restrict (s 0))
      (ν := (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun j : Fin n => s j.succ))
      (f := fun x : ℝ => gaussianPDF 0 1 x)
      (g := fun y : Fin n → ℝ => ∏ j : Fin n, gaussianPDF 0 1 (y j))
      (measurable_gaussianPDF 0 1).aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_gaussianPDF 0 1).comp (measurable_pi_apply j)).aemeasurable
    rw [hprod_mul, ih (fun j => s j.succ) (fun j => hs j.succ), Fin.prod_univ_succ]
    congr 1
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0), withDensity_apply _ (hs 0)]

public theorem normalPi_eq_withDensity (n : ℕ) :
    normalPi n = volume.withDensity (fun x : Fin n → ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(∑ i : Fin n, (x i) ^ 2) / 2))) := by
  unfold normalPi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_fun : ∀ x : Fin n → ℝ,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i : Fin n, (x i) ^ 2) / 2)) =
        ∏ i : Fin n, gaussianPDF 0 1 (x i) := by
    intro x
    have hnn : ∀ i : Fin n, 0 ≤ gaussianPDFReal 0 1 (x i) := fun i => gaussianPDFReal_nonneg 0 1 _
    change _ = ∏ i : Fin n, ENNReal.ofReal (gaussianPDFReal 0 1 (x i))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn i)]
    congr 1
    simp_rw [gaussianPDFReal_std_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [hprod_fun]
  rw [MeasureTheory.volume_pi]
  exact lintegral_pi_gaussianPDF_eq n s hs

public theorem normalPi_map_orthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) :
    (normalPi n).map (fun x : Fin n → ℝ => Q *ᵥ x) = normalPi n := by
  have hdet_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using h
  have hdet_abs : |Q.det| = 1 := by
    have : |Q.det| ^ 2 = 1 := by rw [sq_abs]; exact hdet_sq
    nlinarith [abs_nonneg Q.det]
  have hdet_ne : Q.det ≠ 0 := fun h => by rw [h, abs_zero] at hdet_abs; norm_num at hdet_abs
  have hQinv : Qᵀ = Q⁻¹ := (Matrix.inv_eq_left_inv hQ).symm
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Qᵀ)
      (by
        apply LinearMap.ext; intro x; ext i
        change (Q *ᵥ (Qᵀ *ᵥ x)) i = x i
        rw [Matrix.mulVec_mulVec, hQinv, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro x; ext i
        change (Qᵀ *ᵥ (Q *ᵥ x)) i = x i
        rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec])
  have he_cont : Continuous e :=
    LinearMap.continuous_of_finiteDimensional (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hnorm_eq : ∀ x : Fin n → ℝ, ∑ i : Fin n, ((Q *ᵥ x) i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    intro x
    have hdot : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
      calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
          = (x ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ x) := by rw [Matrix.vecMul_transpose]
        _ = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := (Matrix.dotProduct_mulVec x Qᵀ (Q *ᵥ x)).symm
        _ = x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hQ, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hvol_map : (volume : Measure (Fin n → ℝ)).map e = volume := by
    ext s hs
    rw [Measure.map_apply he_cont.measurable hs, Measure.addHaar_preimage_linearEquiv]
    have hdet_e : LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Q.det := by
      change LinearMap.det (Matrix.toLin' Qᵀ) = Q.det
      rw [LinearMap.det_toLin', Matrix.det_transpose]
    rw [hdet_e, hdet_abs]
    simp
  ext s hs
  change (Measure.map e (normalPi n)) s = (normalPi n) s
  rw [Measure.map_apply he_cont.measurable hs,
    normalPi_eq_withDensity, withDensity_apply _ (hs.preimage he_cont.measurable),
    withDensity_apply _ hs]
  have hcomp : ∫⁻ x in e ⁻¹' s,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
          Real.exp (-(∑ i : Fin n, (x i) ^ 2) / 2)) =
      ∫⁻ x in e ⁻¹' s,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
          Real.exp (-(∑ i : Fin n, (e x i) ^ 2) / 2)) := by
    refine setLIntegral_congr_fun (hs.preimage he_cont.measurable) fun x _ => ?_
    have := hnorm_eq x
    rw [show (∑ i : Fin n, (e x i) ^ 2) = ∑ i : Fin n, ((Q *ᵥ x) i) ^ 2 from rfl, this]
  rw [hcomp]
  have hmeas_g : Measurable (fun y : Fin n → ℝ =>
      s.indicator (fun y => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(∑ i : Fin n, (y i) ^ 2) / 2))) y) := by
    refine Measurable.indicator ?_ hs
    exact (measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))).ennreal_ofReal
  have hlm := lintegral_map hmeas_g he_cont.measurable (μ := volume)
  rw [hvol_map] at hlm
  rw [lintegral_indicator hs] at hlm
  rw [hlm, ← lintegral_indicator (hs.preimage he_cont.measurable)]
  rfl

/-- 显式 `(n + 1) × (n + 1)` Helmert 正交矩阵（第 0 行为 `(1/√(n+1), …, 1/√(n+1))`）。 -/
public noncomputable def helmert (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if i.val = 0 then (Real.sqrt ((n : ℝ) + 1))⁻¹
    else if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
    else if j.val = i.val then -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
    else 0

private lemma card_fin_filter_lt {N : ℕ} (k : Fin N) :
    (Finset.univ.filter fun j : Fin N => j.val < k.val).card = k.val := by
  let f : Fin k.val → Fin N := fun m => ⟨m.val, lt_trans m.isLt k.isLt⟩
  have hinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
  have heq : Finset.univ.filter (fun j : Fin N => j.val < k.val) = Finset.univ.image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    exact ⟨fun h => ⟨⟨j.val, h⟩, rfl⟩, fun ⟨m, hm⟩ => by rw [← hm]; exact m.isLt⟩
  rw [heq, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

public lemma helmert_mul_transpose (n : ℕ) :
    helmert n * (helmert n)ᵀ = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0 <;> by_cases hk0 : k.val = 0
  · have hik : i = k := Fin.ext (hi0.trans hk0.symm)
    rw [ite_eq_left hik]
    simp only [helmert, ite_eq_left hi0, ite_eq_left hk0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    field_simp [hpos.ne']
    rw [Real.sq_sqrt hpos.le]
  · have hik : i ≠ k := fun h => hk0 (h ▸ hi0)
    rw [ite_eq_right hik]
    simp only [helmert, ite_eq_left hi0, ite_eq_right hk0, ← Finset.mul_sum]
    have hsum : ∑ j : Fin (n + 1),
        (if j.val < k.val then (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹
         else if j.val = k.val then -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
         else 0) = 0 := by
      have hkpos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hden_ne : Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j : Fin (n + 1) => j.val < k.val) ∪ {k} ∪
          (Finset.univ.filter fun j : Fin (n + 1) => k.val < j.val) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.val k.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      rw [hsplit, Finset.sum_union, Finset.sum_union]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k.val),
            (if j.val < k.val then (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹
             else if j.val = k.val then -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
             else 0) =
            (k.val : ℝ) * (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹ := by
          have hc := card_fin_filter_lt k
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k.val),
                (if j.val < k.val then (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹
                 else if j.val = k.val then
                   -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
                 else 0)
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k.val),
                  (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹ :=
                Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2
            _ = (k.val : ℝ) * (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹ := by
                rw [Finset.sum_const, hc, nsmul_eq_mul]
        have h2 : ∑ j ∈ ({k} : Finset (Fin (n + 1))),
            (if j.val < k.val then (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹
             else if j.val = k.val then -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
             else 0) =
            -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)) := by
          simp
        have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k.val < j.val),
            (if j.val < k.val then (Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1)))⁻¹
             else if j.val = k.val then -((k.val : ℝ)) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          simp [not_lt.mpr hj.2.le, hj.2.ne']
        rw [h1, h2, h3]; ring
      · rw [Finset.disjoint_left]; intro j hj hk
        rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton] at hk
        exact hj.2.ne (congrArg Fin.val hk)
      · rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_filter] at h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1
        rcases h1 with ⟨_, hlt⟩ | rfl
        · exact lt_asymm hlt h2.2
        · exact lt_irrefl _ h2.2
    rw [hsum, mul_zero]
  · have hik : i ≠ k := fun h => hi0 (h ▸ hk0)
    rw [ite_eq_right hik]
    simp only [helmert, ite_eq_right hi0, ite_eq_left hk0, ← Finset.sum_mul]
    have hsum : ∑ j : Fin (n + 1),
        (if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
         else if j.val = i.val then -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
         else 0) = 0 := by
      have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j : Fin (n + 1) => j.val < i.val) ∪ {i} ∪
          (Finset.univ.filter fun j : Fin (n + 1) => i.val < j.val) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.val i.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      rw [hsplit, Finset.sum_union, Finset.sum_union]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.val),
            (if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
             else if j.val = i.val then -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
             else 0) =
            (i.val : ℝ) * (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹ := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.val),
                (if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
                 else if j.val = i.val then
                   -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
                 else 0)
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.val),
                  (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹ :=
                Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2
            _ = (i.val : ℝ) * (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹ := by
                rw [Finset.sum_const, card_fin_filter_lt i, nsmul_eq_mul]
        have h2 : ∑ j ∈ ({i} : Finset (Fin (n + 1))),
            (if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
             else if j.val = i.val then -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
             else 0) =
            -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)) := by simp
        have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i.val < j.val),
            (if j.val < i.val then (Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1)))⁻¹
             else if j.val = i.val then -((i.val : ℝ)) / Real.sqrt ((i.val : ℝ) * ((i.val : ℝ) + 1))
             else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Finset.mem_filter] at hj; simp [not_lt.mpr hj.2.le, hj.2.ne']
        rw [h1, h2, h3]; ring
      · rw [Finset.disjoint_left]; intro j hj hk
        rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton] at hk
        exact hj.2.ne (congrArg Fin.val hk)
      · rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_filter] at h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1
        rcases h1 with ⟨_, hlt⟩ | rfl
        · exact lt_asymm hlt h2.2
        · exact lt_irrefl _ h2.2
    rw [hsum, zero_mul]
  · -- both i, k > 0
    have hsum_row : ∀ m : Fin (n + 1), m.val ≠ 0 →
        ∑ j : Fin (n + 1), helmert n m j * helmert n m j = 1 := by
      intro m hm0
      have hmpos : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hden_pos : 0 < (m.val : ℝ) * ((m.val : ℝ) + 1) := by positivity
      have hden_ne : Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr hden_pos).ne'
      have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j : Fin (n + 1) => j.val < m.val) ∪ {m} ∪
          (Finset.univ.filter fun j : Fin (n + 1) => m.val < j.val) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.val m.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      rw [hsplit, Finset.sum_union, Finset.sum_union]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < m.val),
            helmert n m j * helmert n m j =
            (m.val : ℝ) * ((Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹ *
              (Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹) := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < m.val),
                helmert n m j * helmert n m j
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < m.val),
                  ((Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹ *
                    (Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹) :=
                Finset.sum_congr rfl fun j hj => by
                  simp [helmert, hm0, (Finset.mem_filter.mp hj).2]
            _ = (m.val : ℝ) * ((Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹ *
                  (Real.sqrt ((m.val : ℝ) * ((m.val : ℝ) + 1)))⁻¹) := by
                rw [Finset.sum_const, card_fin_filter_lt m, nsmul_eq_mul]
        have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => m.val < j.val),
            helmert n m j * helmert n m j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Finset.mem_filter] at hj; simp [helmert, hm0, not_lt.mpr hj.2.le, hj.2.ne']
        rw [h1, h3, Finset.sum_singleton]
        simp only [helmert, ite_eq_right hm0, lt_irrefl, ite_false, ite_true, add_zero]
        field_simp [hden_ne]
        rw [Real.sq_sqrt hden_pos.le]
        ring
      · rw [Finset.disjoint_left]; intro j hj hk
        rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton] at hk
        exact hj.2.ne (congrArg Fin.val hk)
      · rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_filter] at h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1
        rcases h1 with ⟨_, hlt⟩ | rfl
        · exact lt_asymm hlt h2.2
        · exact lt_irrefl _ h2.2
    have hsum_off : ∀ a b : Fin (n + 1), a.val ≠ 0 → a.val < b.val →
        ∑ j : Fin (n + 1), helmert n a j * helmert n b j = 0 := by
      intro a b ha0 hab
      have hb0 : b.val ≠ 0 := by omega
      have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j : Fin (n + 1) => j.val < a.val) ∪ {a} ∪
          (Finset.univ.filter fun j : Fin (n + 1) => a.val < j.val) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j.val a.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      rw [hsplit, Finset.sum_union, Finset.sum_union]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < a.val),
            helmert n a j * helmert n b j =
            (a.val : ℝ) * ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)))⁻¹ *
              (Real.sqrt ((b.val : ℝ) * ((b.val : ℝ) + 1)))⁻¹) := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < a.val),
                helmert n a j * helmert n b j
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < a.val),
                  ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)))⁻¹ *
                    (Real.sqrt ((b.val : ℝ) * ((b.val : ℝ) + 1)))⁻¹) :=
                Finset.sum_congr rfl fun j hj => by
                  have hlt := (Finset.mem_filter.mp hj).2
                  simp [helmert, ha0, hb0, hlt, lt_trans hlt hab]
            _ = (a.val : ℝ) * ((Real.sqrt ((a.val : ℝ) * ((a.val : ℝ) + 1)))⁻¹ *
                  (Real.sqrt ((b.val : ℝ) * ((b.val : ℝ) + 1)))⁻¹) := by
                rw [Finset.sum_const, card_fin_filter_lt a, nsmul_eq_mul]
        have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => a.val < j.val),
            helmert n a j * helmert n b j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Finset.mem_filter] at hj
            simp [helmert, ha0, not_lt.mpr hj.2.le, hj.2.ne']
        rw [h1, h3, Finset.sum_singleton]
        simp only [helmert, ite_eq_right ha0, ite_eq_right hb0, lt_irrefl, ite_false, ite_true,
          ite_eq_left hab, add_zero]
        ring
      · rw [Finset.disjoint_left]; intro j hj hk
        rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton] at hk
        exact hj.2.ne (congrArg Fin.val hk)
      · rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_filter] at h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1
        rcases h1 with ⟨_, hlt⟩ | rfl
        · exact lt_asymm hlt h2.2
        · exact lt_irrefl _ h2.2
    rcases lt_trichotomy i.val k.val with h | h | h
    · rw [ite_eq_right (fun heq => h.ne (congrArg Fin.val heq))]
      exact hsum_off i k hi0 h
    · have hik : i = k := Fin.ext h
      subst hik; rw [ite_eq_left rfl]; exact hsum_row i hi0
    · rw [ite_eq_right (fun heq => h.ne' (congrArg Fin.val heq))]
      rw [show (∑ j : Fin (n + 1), helmert n i j * helmert n k j) =
          ∑ j : Fin (n + 1), helmert n k j * helmert n i j from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      exact hsum_off k i hk0 h

public lemma helmert_transpose_mul (n : ℕ) :
    (helmert n)ᵀ * helmert n = 1 :=
  mul_eq_one_comm.mp (helmert_mul_transpose n)

/-- Cochran 联合分布定理（标准与一般正态样本）：
对 `n ≥ 1`（样本容量 `n + 1 ≥ 2`）、`μ : ℝ`、`0 < v : ℝ≥0`，
`(√(n+1) * (X̄ - μ) / √v, n * S² / v)` 的联合分布精确等于
`(gaussianReal 0 1).prod (gammaMeasure (n / 2) (1 / 2))`。 -/
public theorem cochran_joint_law (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v)).map
      (fun x : Fin (n + 1) → ℝ =>
        (Real.sqrt ((n : ℝ) + 1) * (sampleMean (n + 1) x - μ) / Real.sqrt (v : ℝ),
          (n : ℝ) * sampleVar (n + 1) x / (v : ℝ))) =
      (gaussianReal 0 1).prod (gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hsv_ne : Real.sqrt (v : ℝ) ≠ 0 := hsv_pos.ne'
  have hsn_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have haff : (normalPi (n + 1)).map (fun y : Fin (n + 1) → ℝ =>
        fun i : Fin (n + 1) => μ + Real.sqrt (v : ℝ) * y i) =
      Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v) := by
    unfold normalPi
    have h1d : (gaussianReal 0 1).map (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) =
        gaussianReal μ v := by
      have hscale : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) =
          gaussianReal 0 v := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · apply NNReal.coe_injective
          simp [Real.sq_sqrt hvpos.le]
      have htr : (gaussianReal 0 v).map (fun y : ℝ => μ + y) = gaussianReal μ v := by
        simpa using gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) (y := μ)
      rw [← htr, ← hscale, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hmp := measurePreserving_pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
      (fun _ : Fin (n + 1) => gaussianReal μ v)
      (fun _ => ⟨by fun_prop, h1d⟩)
    exact hmp.map_eq
  rw [← haff, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp_std :
      (fun x : Fin (n + 1) → ℝ =>
        (Real.sqrt ((n : ℝ) + 1) * (sampleMean (n + 1) x - μ) / Real.sqrt (v : ℝ),
          (n : ℝ) * sampleVar (n + 1) x / (v : ℝ))) ∘
      (fun y : Fin (n + 1) → ℝ => fun i => μ + Real.sqrt (v : ℝ) * y i) =
      fun y : Fin (n + 1) → ℝ =>
        (Real.sqrt ((n : ℝ) + 1) * sampleMean (n + 1) y,
          ∑ i : Fin (n + 1), (y i - sampleMean (n + 1) y) ^ 2) := by
    ext y
    · have hmean : sampleMean (n + 1) (fun i => μ + Real.sqrt (v : ℝ) * y i) =
          μ + Real.sqrt (v : ℝ) * sampleMean (n + 1) y := by
        unfold sampleMean
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hn1]
      simp only [Function.comp_apply, hmean]
      field_simp [hsv_ne]; ring
    · have hmean : sampleMean (n + 1) (fun i => μ + Real.sqrt (v : ℝ) * y i) =
          μ + Real.sqrt (v : ℝ) * sampleMean (n + 1) y := by
        unfold sampleMean
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hn1]
      simp only [Function.comp_apply, sampleVar, hmean]
      have hterm : ∀ i : Fin (n + 1),
          ((μ + Real.sqrt (v : ℝ) * y i) - (μ + Real.sqrt (v : ℝ) * sampleMean (n + 1) y)) ^ 2 =
            (v : ℝ) * (y i - sampleMean (n + 1) y) ^ 2 := by
        intro i
        have : (μ + Real.sqrt (v : ℝ) * y i) - (μ + Real.sqrt (v : ℝ) * sampleMean (n + 1) y) =
            Real.sqrt (v : ℝ) * (y i - sampleMean (n + 1) y) := by ring
        rw [this, mul_pow, Real.sq_sqrt hvpos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0, hvpos.ne']; ring
  rw [hcomp_std]
  -- Apply Helmert orthogonal transformation
  let H := helmert n
  have hH_orth : Hᵀ * H = 1 := helmert_transpose_mul n
  have hH_map := normalPi_map_orthogonal H hH_orth
  have hident :
      (fun y : Fin (n + 1) → ℝ =>
        (Real.sqrt ((n : ℝ) + 1) * sampleMean (n + 1) y,
          ∑ i : Fin (n + 1), (y i - sampleMean (n + 1) y) ^ 2)) =
      (fun z : Fin (n + 1) → ℝ => (z 0, ∑ j : Fin n, (z j.succ) ^ 2)) ∘
      (fun y : Fin (n + 1) → ℝ => H *ᵥ y) := by
    ext y
    · simp only [Function.comp_apply, H, helmert, Matrix.mulVec, dotProduct, Fin.val_zero,
        ite_true, ← Finset.mul_sum, sampleMean]
      have hsn_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := hsn_pos.ne'
      push_cast
      field_simp [hsn_ne]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    · have hnorm_eq : ∑ i : Fin (n + 1), ((H *ᵥ y) i) ^ 2 = ∑ i : Fin (n + 1), (y i) ^ 2 := by
        have hdot : (H *ᵥ y) ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ y := by
          calc (H *ᵥ y) ⬝ᵥ (H *ᵥ y)
              = (y ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ y) := by rw [Matrix.vecMul_transpose]
            _ = y ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ y)) := (Matrix.dotProduct_mulVec y Hᵀ (H *ᵥ y)).symm
            _ = y ⬝ᵥ ((Hᵀ * H) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
            _ = y ⬝ᵥ y := by rw [hH_orth, Matrix.one_mulVec]
        simpa [dotProduct, sq] using hdot
      have hz0 : (H *ᵥ y) 0 = Real.sqrt ((n : ℝ) + 1) * sampleMean (n + 1) y := by
        simp only [H, helmert, Matrix.mulVec, dotProduct, Fin.val_zero,
          ite_true, ← Finset.mul_sum, sampleMean]
        have hsn_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := hsn_pos.ne'
        push_cast
        field_simp [hsn_ne]
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hvar_id : ∑ i : Fin (n + 1), (y i - sampleMean (n + 1) y) ^ 2 =
          (∑ i : Fin (n + 1), (y i) ^ 2) - ((n : ℝ) + 1) * (sampleMean (n + 1) y) ^ 2 := by
        have hsum_y : ∑ i : Fin (n + 1), y i = ((n : ℝ) + 1) * sampleMean (n + 1) y := by
          unfold sampleMean; push_cast; field_simp
        calc ∑ i : Fin (n + 1), (y i - sampleMean (n + 1) y) ^ 2
            = ∑ i : Fin (n + 1), ((y i) ^ 2 - 2 * sampleMean (n + 1) y * y i +
                (sampleMean (n + 1) y) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin (n + 1), (y i) ^ 2) -
                2 * sampleMean (n + 1) y * (∑ i : Fin (n + 1), y i) +
                ((n : ℝ) + 1) * (sampleMean (n + 1) y) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
          _ = (∑ i : Fin (n + 1), (y i) ^ 2) - ((n : ℝ) + 1) * (sampleMean (n + 1) y) ^ 2 := by
              rw [hsum_y]; ring
      have hz0_sq : ((H *ᵥ y) 0) ^ 2 = ((n : ℝ) + 1) * (sampleMean (n + 1) y) ^ 2 := by
        rw [hz0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hsucc : ∑ j : Fin n, ((H *ᵥ y) j.succ) ^ 2 =
          (∑ i : Fin (n + 1), ((H *ᵥ y) i) ^ 2) - ((H *ᵥ y) 0) ^ 2 := by
        have := Fin.sum_univ_succ (fun i : Fin (n + 1) => ((H *ᵥ y) i) ^ 2)
        linarith
      simp only [Function.comp_apply, hvar_id, ← hnorm_eq, ← hz0_sq, hsucc]
  rw [hident, ← Measure.map_map (by fun_prop) (by fun_prop), hH_map]
  have hsplit : MeasurePreserving
      (fun z : Fin (n + 1) → ℝ => (z 0, fun j : Fin n => z j.succ))
      (normalPi (n + 1)) ((gaussianReal 0 1).prod (normalPi n)) := by
    unfold normalPi
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
  have hfactor : (fun z : Fin (n + 1) → ℝ => (z 0, ∑ j : Fin n, (z j.succ) ^ 2)) =
      (Prod.map id (fun w : Fin n → ℝ => ∑ j : Fin n, (w j) ^ 2)) ∘
      (fun z : Fin (n + 1) → ℝ => (z 0, fun j : Fin n => z j.succ)) := rfl
  rw [hfactor, ← Measure.map_map (by fun_prop) (by fun_prop), hsplit.map_eq,
    ← Measure.map_prod_map (gaussianReal 0 1) (normalPi n)
      measurable_id
      (by fun_prop : Measurable fun w : Fin n → ℝ => ∑ j, (w j) ^ 2),
    Measure.map_id, normalPi_map_sum_sq n hn]

/-- 样本方差枢轴量 `(n) * S² / v` 服从 `χ²(n)`（样本容量 `n + 1 ≥ 2`）。 -/
public theorem varPivot_hasLaw_chiSq (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v)).map
      (fun x : Fin (n + 1) → ℝ => (n : ℝ) * sampleVar (n + 1) x / (v : ℝ)) =
      gammaMeasure ((n : ℝ) / 2) (1 / 2) := by
  have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have h := congrArg (Measure.map Prod.snd) (cochran_joint_law n hn μ v hv)
  rw [Measure.map_map measurable_snd (by fun_prop),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- 样本方差几乎处处严格为正（样本容量 `n + 1 ≥ 2`，`v > 0`）。 -/
public theorem ae_sampleVar_pos (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v)),
      0 < sampleVar (n + 1) x := by
  have hlaw := varPivot_hasLaw_chiSq n hn μ v hv
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hzero : (gammaMeasure ((n : ℝ) / 2) (1 / 2)) (Iic (0 : ℝ)) = 0 := by
    rw [gammaMeasure_eq_Ioi, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hempty : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by ext x; simp
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hpre : (Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v))
      {x : Fin (n + 1) → ℝ | (n : ℝ) * sampleVar (n + 1) x / (v : ℝ) ≤ 0} = 0 := by
    have h := congrArg (fun ν : Measure ℝ => ν (Iic (0 : ℝ))) hlaw
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hzero] at h
    exact h
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hpre
  simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx)
    hvpos.le

/-! ### Part 4: Student-$t$ 比值分布定理 -/

public theorem map_div_sqrt_chiSq_eq_tMeasure {ν : ℝ} (hν : 0 < ν) :
    ((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))).map
        (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν)) =
      tMeasure ν := by
  have : IsProbabilityMeasure (gammaMeasure (ν / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
  rw [gammaMeasure_eq_Ioi (ν / 2) (1 / 2),
    show gammaPDF (ν / 2) (1 / 2) =
      fun x => ENNReal.ofReal (gammaPDFReal (ν / 2) (1 / 2) x) from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_gammaPDFReal (ν / 2) (1 / 2)).ennreal_ofReal
      (measurable_measure_prodMk_right (hs.preimage (by fun_prop)))]
  dsimp only [Pi.mul_apply]
  have hinner : ∀ w ∈ Ioi (0 : ℝ),
      (gaussianReal 0 1)
          ((fun z : ℝ => (z, w)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν)) ⁻¹' s)) =
        ENNReal.ofReal (Real.sqrt (w / ν)) *
          ∫⁻ t in s, gaussianPDF 0 1 (t * Real.sqrt (w / ν)) := by
    intro w hw
    have hwpos : 0 < w := hw
    have hcpos : 0 < Real.sqrt (w / ν) := Real.sqrt_pos.mpr (div_pos hwpos hν)
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ (by measurability)]
    have hpre : (fun t : ℝ => t * Real.sqrt (w / ν)) '' s =
        (fun z : ℝ => (z, w)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν)) ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        change (t * Real.sqrt (w / ν)) / Real.sqrt (w / ν) ∈ s
        rwa [mul_div_cancel_right₀ _ hcpos.ne']
      · intro hz
        refine ⟨z / Real.sqrt (w / ν), hz, div_mul_cancel₀ z hcpos.ne'⟩
    rw [← hpre]
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      hs (f := fun t : ℝ => t * Real.sqrt (w / ν))
      (f' := fun _ => Real.sqrt (w / ν) • ContinuousLinearMap.id ℝ ℝ)
      (fun t _ => by
        have hf : Real.sqrt (w / ν) • ContinuousLinearMap.id ℝ ℝ =
            ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (w / ν)) := by
          ext; simp [mul_comm]
        rw [hf]
        simpa [mul_comm] using
          ((hasDerivAt_id t).mul_const (Real.sqrt (w / ν))).hasFDerivAt.hasFDerivWithinAt)
      (fun t1 _ t2 _ h => mul_right_cancel₀ hcpos.ne' h)
      (gaussianPDF 0 1)
    rw [hchg]
    have hm_g : Measurable (fun t : ℝ => gaussianPDF 0 1 (t * Real.sqrt (w / ν))) :=
      (measurable_gaussianPDF 0 1).comp (by fun_prop)
    rw [← lintegral_const_mul (ENNReal.ofReal (Real.sqrt (w / ν))) hm_g]
    refine setLIntegral_congr_fun hs fun t _ => ?_
    rw [abs_det_smul_id hcpos]
  have hswap :
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal (ν / 2) (1 / 2) w) *
          (gaussianReal 0 1)
            ((fun z : ℝ => (z, w)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν)) ⁻¹' s)) =
        ∫⁻ t in s, ∫⁻ w in Ioi (0 : ℝ),
          gammaPDF (ν / 2) (1 / 2) w *
            (ENNReal.ofReal (Real.sqrt (w / ν)) * gaussianPDF 0 1 (t * Real.sqrt (w / ν))) := by
    calc ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal (ν / 2) (1 / 2) w) *
            (gaussianReal 0 1)
              ((fun z : ℝ => (z, w)) ⁻¹' ((fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν)) ⁻¹' s))
        = ∫⁻ w in Ioi (0 : ℝ), gammaPDF (ν / 2) (1 / 2) w *
            (ENNReal.ofReal (Real.sqrt (w / ν)) *
              ∫⁻ t in s, gaussianPDF 0 1 (t * Real.sqrt (w / ν))) :=
          setLIntegral_congr_fun measurableSet_Ioi fun w hw => by rw [hinner w hw]; rfl
      _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ t in s,
            gammaPDF (ν / 2) (1 / 2) w *
              (ENNReal.ofReal (Real.sqrt (w / ν)) * gaussianPDF 0 1 (t * Real.sqrt (w / ν))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
          have hm_g : Measurable (fun t : ℝ => gaussianPDF 0 1 (t * Real.sqrt (w / ν))) :=
            (measurable_gaussianPDF 0 1).comp (by fun_prop)
          rw [← mul_assoc,
            ← lintegral_const_mul
              (gammaPDF (ν / 2) (1 / 2) w * ENNReal.ofReal (Real.sqrt (w / ν))) hm_g]
          refine setLIntegral_congr_fun hs fun _ _ => mul_assoc _ _ _
      _ = ∫⁻ t in s, ∫⁻ w in Ioi (0 : ℝ),
            gammaPDF (ν / 2) (1 / 2) w *
              (ENNReal.ofReal (Real.sqrt (w / ν)) * gaussianPDF 0 1 (t * Real.sqrt (w / ν))) := by
          refine lintegral_lintegral_swap ?_
          exact ((measurable_gammaPDFReal (ν / 2) (1 / 2)).ennreal_ofReal.comp measurable_fst |>.mul
            ((Real.continuous_sqrt.measurable.comp (measurable_fst.div_const ν)).ennreal_ofReal.mul
              ((measurable_gaussianPDF 0 1).comp (measurable_snd.mul
                (Real.continuous_sqrt.measurable.comp (measurable_fst.div_const ν)))))).aemeasurable
  rw [hswap]
  unfold tMeasure
  rw [withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun t _ => ?_
  let r : ℝ := (1 + t ^ 2 / ν) / 2
  have hrpos : 0 < r := by dsimp [r]; positivity
  let C : ℝ := ((1 / 2 : ℝ) ^ (ν / 2) / Real.Gamma (ν / 2)) *
    (Real.sqrt (ν * (2 * Real.pi)))⁻¹
  have hCnn : 0 ≤ C := by
    have := Real.Gamma_pos_of_pos (show 0 < ν / 2 by linarith)
    dsimp [C]; positivity
  have hfactor : ∀ w ∈ Ioi (0 : ℝ),
      gammaPDF (ν / 2) (1 / 2) w *
          (ENNReal.ofReal (Real.sqrt (w / ν)) * gaussianPDF 0 1 (t * Real.sqrt (w / ν))) =
        ENNReal.ofReal C *
          ENNReal.ofReal (w ^ ((ν + 1) / 2 - 1) * Real.exp (-r * w)) := by
    intro w hw
    have hwpos : 0 < w := hw
    change ENNReal.ofReal (gammaPDFReal (ν / 2) (1 / 2) w) *
        (ENNReal.ofReal (Real.sqrt (w / ν)) *
          ENNReal.ofReal (gaussianPDFReal 0 1 (t * Real.sqrt (w / ν)))) = _
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by linarith) (by norm_num) _),
      ← ENNReal.ofReal_mul hCnn]
    congr 1
    rw [gammaPDFReal_eq_of_pos hwpos, gaussianPDFReal_std_eq, Real.sqrt_div hwpos.le ν]
    have hsq : (t * (Real.sqrt w / Real.sqrt ν)) ^ 2 = t ^ 2 * w / ν := by
      rw [mul_pow, div_pow, Real.sq_sqrt hwpos.le, Real.sq_sqrt hν.le]; ring
    rw [hsq]
    have hexp : Real.exp (-(1 / 2) * w) * Real.exp (-(t ^ 2 * w / ν) / 2) =
        Real.exp (-r * w) := by
      rw [← Real.exp_add]; congr 1; dsimp [r]; ring
    have hwp : w ^ (ν / 2 - 1) * Real.sqrt w = w ^ ((ν + 1) / 2 - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hwpos]; congr 1; ring
    have hsn : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc (1 / 2 : ℝ) ^ (ν / 2) / Real.Gamma (ν / 2) * (w ^ (ν / 2 - 1) * Real.exp (-(1 / 2) * w)) *
            (Real.sqrt w / Real.sqrt ν *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 * w / ν) / 2)))
        = C * (w ^ (ν / 2 - 1) * Real.sqrt w) *
            (Real.exp (-(1 / 2) * w) * Real.exp (-(t ^ 2 * w / ν) / 2)) := by
          dsimp [C]; rw [Real.sqrt_mul hν.le (2 * Real.pi)]; field_simp [hsn, hs2pi]
      _ = C * (w ^ ((ν + 1) / 2 - 1) * Real.exp (-r * w)) := by rw [hwp, hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hfactor,
    lintegral_const_mul _ (by
      exact (measurable_id.pow_const _ |>.mul
        (Real.continuous_exp.measurable.comp (by fun_prop))).ennreal_ofReal),
    lintegral_Ioi_rpow_mul_exp (by linarith) hrpos,
    ← ENNReal.ofReal_mul hCnn]
  congr 1
  unfold tPDF
  rw [ite_eq_left hν]
  dsimp [C, r]
  have h1t_pos : 0 < 1 + t ^ 2 / ν := by positivity
  have hr_split : ((1 + t ^ 2 / ν) / 2) ^ ((ν + 1) / 2) =
      (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) * (1 / 2 : ℝ) ^ ((ν + 1) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow h1t_pos.le (by norm_num), one_div]
  have hhalf_ratio : (1 / 2 : ℝ) ^ (ν / 2) / (1 / 2 : ℝ) ^ ((ν + 1) / 2) = Real.sqrt 2 := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
      show ν / 2 - (ν + 1) / 2 = -(1 / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
  rw [hr_split, show Real.sqrt (ν * (2 * Real.pi)) = Real.sqrt 2 * Real.sqrt (ν * Real.pi) by
    rw [show ν * (2 * Real.pi) = 2 * (ν * Real.pi) by ring, Real.sqrt_mul (by norm_num)],
    show -(ν + 1) / 2 = -((ν + 1) / 2) by ring, Real.rpow_neg h1t_pos.le]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsνpi : Real.sqrt (ν * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hgν : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hhalf_ne : (1 / 2 : ℝ) ^ ((ν + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h1t_rpow_ne : (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1t_pos _).ne'
  calc (1 / 2 : ℝ) ^ (ν / 2) / Real.Gamma (ν / 2) * (Real.sqrt 2 * Real.sqrt (ν * Real.pi))⁻¹ *
          (Real.Gamma ((ν + 1) / 2) /
            ((1 + t ^ 2 / ν) ^ ((ν + 1) / 2) * (1 / 2 : ℝ) ^ ((ν + 1) / 2)))
      = ((1 / 2 : ℝ) ^ (ν / 2) / (1 / 2 : ℝ) ^ ((ν + 1) / 2)) *
          (Real.Gamma ((ν + 1) / 2) /
            (Real.sqrt 2 * Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
          ((1 + t ^ 2 / ν) ^ ((ν + 1) / 2))⁻¹ := by
        field_simp [hs2, hsνpi, hgν, hhalf_ne, h1t_rpow_ne]
    _ = Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
          ((1 + t ^ 2 / ν) ^ ((ν + 1) / 2))⁻¹ := by
        rw [hhalf_ratio]; field_simp [hs2, hsνpi, hgν]

public theorem isProbabilityMeasure_tMeasure {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (tMeasure ν) := by
  have : IsProbabilityMeasure (gammaMeasure (ν / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  constructor
  rw [← map_div_sqrt_chiSq_eq_tMeasure hν,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- 均值枢轴量 `(X̄ - μ) / (S / √(n+1))` 在正态样本下精确服从 `t(n)`（样本容量 `n + 1 ≥ 2`）。 -/
public theorem meanPivot_hasLaw_t (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi (fun _ : Fin (n + 1) => gaussianReal μ v)).map
      (fun x : Fin (n + 1) → ℝ =>
        (sampleMean (n + 1) x - μ) / (Real.sqrt (sampleVar (n + 1) x) / Real.sqrt ((n : ℝ) + 1))) =
      tMeasure (n : ℝ) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsv_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  have hsn_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcochran := cochran_joint_law n hn μ v hv
  have hcomp :
      (fun x : Fin (n + 1) → ℝ =>
        (sampleMean (n + 1) x - μ) / (Real.sqrt (sampleVar (n + 1) x) / Real.sqrt ((n : ℝ) + 1))) =
      (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / (n : ℝ))) ∘
      (fun x : Fin (n + 1) → ℝ =>
        (Real.sqrt ((n : ℝ) + 1) * (sampleMean (n + 1) x - μ) / Real.sqrt (v : ℝ),
          (n : ℝ) * sampleVar (n + 1) x / (v : ℝ))) := by
    ext x
    simp only [Function.comp_apply]
    have hdiv : ((n : ℝ) * sampleVar (n + 1) x / (v : ℝ)) / (n : ℝ) =
        sampleVar (n + 1) x / (v : ℝ) := by field_simp [hn_pos.ne']
    rw [hdiv, Real.sqrt_div (by
      unfold sampleVar
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by push_cast; linarith))]
    by_cases hs : Real.sqrt (sampleVar (n + 1) x) = 0
    · simp [hs]
    · field_simp [hsv_ne, hsn_ne, hs]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    hcochran, map_div_sqrt_chiSq_eq_tMeasure hn_pos]

/-! ### Part 5: Fisher-$F$ 比值分布定理 -/

public theorem map_ratio_chiSq_eq_fMeasure {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ((gammaMeasure (d1 / 2) (1 / 2)).prod (gammaMeasure (d2 / 2) (1 / 2))).map
        (fun p : ℝ × ℝ => (p.1 / d1) / (p.2 / d2)) =
      fMeasure d1 d2 := by
  have : IsProbabilityMeasure (gammaMeasure (d1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  have : IsProbabilityMeasure (gammaMeasure (d2 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
  rw [gammaMeasure_eq_Ioi (d2 / 2) (1 / 2),
    show gammaPDF (d2 / 2) (1 / 2) = fun x => ENNReal.ofReal (gammaPDFReal (d2 / 2) (1 / 2) x)
      from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_gammaPDFReal (d2 / 2) (1 / 2)).ennreal_ofReal
      (measurable_measure_prodMk_right (hs.preimage (by fun_prop)))]
  dsimp only [Pi.mul_apply]
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      (gammaMeasure (d1 / 2) (1 / 2))
          ((fun u : ℝ => (u, v)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 / d1) / (p.2 / d2)) ⁻¹' s)) =
        ENNReal.ofReal ((d1 / d2) * v) *
          ∫⁻ t in s ∩ Ioi 0, gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t) := by
    intro v hv
    have hvpos : 0 < v := hv
    have hcpos : 0 < (d1 / d2) * v := by positivity
    rw [gammaMeasure_eq_Ioi (d1 / 2) (1 / 2), withDensity_apply _ (by measurability),
      Measure.restrict_restrict (by measurability)]
    have hpre : (fun t : ℝ => (d1 / d2) * v * t) '' (s ∩ Ioi 0) =
        (fun u : ℝ => (u, v)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 / d1) / (p.2 / d2)) ⁻¹' s) ∩ Ioi 0 := by
      ext u
      constructor
      · rintro ⟨t, ⟨hts, htpos⟩, rfl⟩
        refine ⟨?_, mul_pos hcpos htpos⟩
        change (((d1 / d2) * v * t) / d1) / (v / d2) ∈ s
        have : (((d1 / d2) * v * t) / d1) / (v / d2) = t := by
          field_simp [hd1.ne', hd2.ne', hvpos.ne']
        rwa [this]
      · rintro ⟨hus, hupos⟩
        refine ⟨(u / d1) / (v / d2), ⟨hus, div_pos (div_pos hupos hd1) (div_pos hvpos hd2)⟩, ?_⟩
        field_simp [hd1.ne', hd2.ne', hvpos.ne']
    rw [← hpre]
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (s := s ∩ Ioi (0 : ℝ)) (hs.inter measurableSet_Ioi) (f := fun t : ℝ => (d1 / d2) * v * t)
      (f' := fun _ => ((d1 / d2) * v) • ContinuousLinearMap.id ℝ ℝ)
      (fun t _ => by
        have hf : ((d1 / d2) * v) • ContinuousLinearMap.id ℝ ℝ =
            ContinuousLinearMap.toSpanSingleton ℝ ((d1 / d2) * v) := by
          ext; simp [mul_comm]
        rw [hf]
        simpa only [mul_one, id_eq] using
          ((hasDerivAt_id t).const_mul ((d1 / d2) * v)).hasFDerivAt.hasFDerivWithinAt)
      (fun t1 _ t2 _ h => mul_left_cancel₀ hcpos.ne' h)
      (gammaPDF (d1 / 2) (1 / 2))
    rw [hchg]
    have hm_g : Measurable (fun t : ℝ => gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) :=
      (measurable_gammaPDFReal (d1 / 2) (1 / 2)).ennreal_ofReal.comp (by fun_prop)
    rw [← lintegral_const_mul (ENNReal.ofReal ((d1 / d2) * v)) hm_g]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t _ => ?_
    rw [abs_det_smul_id hcpos]
  have hswap :
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal (d2 / 2) (1 / 2) v) *
          (gammaMeasure (d1 / 2) (1 / 2))
            ((fun u : ℝ => (u, v)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 / d1) / (p.2 / d2)) ⁻¹' s)) =
        ∫⁻ t in s ∩ Ioi 0, ∫⁻ v in Ioi (0 : ℝ),
          gammaPDF (d2 / 2) (1 / 2) v *
            (ENNReal.ofReal ((d1 / d2) * v) * gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) := by
    calc ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal (d2 / 2) (1 / 2) v) *
            (gammaMeasure (d1 / 2) (1 / 2))
              ((fun u : ℝ => (u, v)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 / d1) / (p.2 / d2)) ⁻¹' s))
        = ∫⁻ v in Ioi (0 : ℝ), gammaPDF (d2 / 2) (1 / 2) v *
            (ENNReal.ofReal ((d1 / d2) * v) *
              ∫⁻ t in s ∩ Ioi 0, gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) :=
          setLIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [hinner v hv]; rfl
      _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in s ∩ Ioi 0,
            gammaPDF (d2 / 2) (1 / 2) v *
              (ENNReal.ofReal ((d1 / d2) * v) * gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
          have hm_g : Measurable (fun t : ℝ => gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) :=
            (measurable_gammaPDFReal (d1 / 2) (1 / 2)).ennreal_ofReal.comp (by fun_prop)
          rw [← mul_assoc,
            ← lintegral_const_mul
              (gammaPDF (d2 / 2) (1 / 2) v * ENNReal.ofReal ((d1 / d2) * v)) hm_g]
          refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun _ _ => mul_assoc _ _ _
      _ = ∫⁻ t in s ∩ Ioi 0, ∫⁻ v in Ioi (0 : ℝ),
            gammaPDF (d2 / 2) (1 / 2) v *
              (ENNReal.ofReal ((d1 / d2) * v) * gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) := by
          refine lintegral_lintegral_swap ?_
          exact ((measurable_gammaPDFReal (d2 / 2) (1 / 2)).ennreal_ofReal.comp measurable_fst
            |>.mul
            ((measurable_const.mul measurable_fst).ennreal_ofReal.mul
              ((measurable_gammaPDFReal (d1 / 2) (1 / 2)).ennreal_ofReal.comp
                ((measurable_const.mul measurable_fst).mul measurable_snd)))).aemeasurable
  rw [hswap]
  unfold fMeasure
  rw [withDensity_apply _ hs]
  have hzero_rhs : ∫⁻ t in s, ENNReal.ofReal (fPDF d1 d2 t) =
      ∫⁻ t in s ∩ Ioi 0, ENNReal.ofReal (fPDF d1 d2 t) := by
    have hsplit : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
      ext t
      exact ⟨fun ht => (lt_or_ge 0 t).elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr ⟨ht, h⟩),
        fun h => h.elim And.left And.left⟩
    conv_lhs => rw [hsplit]
    have hdisj_f : Disjoint (s ∩ Ioi (0 : ℝ)) (s ∩ Iic (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2
    rw [lintegral_union (hs.inter measurableSet_Iic) hdisj_f]
    have hz : ∫⁻ t in s ∩ Iic 0, ENNReal.ofReal (fPDF d1 d2 t) = 0 := by
      have : ∀ t ∈ s ∩ Iic 0, ENNReal.ofReal (fPDF d1 d2 t) = 0 := fun t ht => by
        simp [fPDF, not_lt.mpr ht.2]
      rw [setLIntegral_congr_fun (hs.inter measurableSet_Iic) this, lintegral_zero]
    rw [hz, add_zero]
  rw [hzero_rhs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht => ?_
  have htpos : 0 < t := ht.2
  let r : ℝ := (1 + (d1 / d2) * t) / 2
  have hrpos : 0 < r := by dsimp [r]; positivity
  let C : ℝ := ((1 / 2 : ℝ) ^ ((d1 + d2) / 2) / (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2))) *
    (d1 / d2) ^ (d1 / 2) * t ^ (d1 / 2 - 1)
  have hCnn : 0 ≤ C := by
    have := Real.Gamma_pos_of_pos (show 0 < d1 / 2 by linarith)
    have := Real.Gamma_pos_of_pos (show 0 < d2 / 2 by linarith)
    dsimp [C]; positivity
  have hfactor : ∀ v ∈ Ioi (0 : ℝ),
      gammaPDF (d2 / 2) (1 / 2) v *
          (ENNReal.ofReal ((d1 / d2) * v) * gammaPDF (d1 / 2) (1 / 2) ((d1 / d2) * v * t)) =
        ENNReal.ofReal C *
          ENNReal.ofReal (v ^ ((d1 + d2) / 2 - 1) * Real.exp (-r * v)) := by
    intro v hv
    have hvpos : 0 < v := hv
    change ENNReal.ofReal (gammaPDFReal (d2 / 2) (1 / 2) v) *
        (ENNReal.ofReal ((d1 / d2) * v) *
          ENNReal.ofReal (gammaPDFReal (d1 / 2) (1 / 2) ((d1 / d2) * v * t))) = _
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by linarith) (by norm_num) _),
      ← ENNReal.ofReal_mul hCnn]
    congr 1
    rw [gammaPDFReal_eq_of_pos hvpos, gammaPDFReal_eq_of_pos (by positivity),
      Real.mul_rpow (by positivity) htpos.le,
      Real.mul_rpow (by positivity) hvpos.le]
    have hr_add : (1 / 2 : ℝ) ^ (d1 / 2) * (1 / 2 : ℝ) ^ (d2 / 2) =
        (1 / 2 : ℝ) ^ ((d1 + d2) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hd_pow : (d1 / d2) * (d1 / d2) ^ (d1 / 2 - 1) = (d1 / d2) ^ (d1 / 2) := by
      calc (d1 / d2) * (d1 / d2) ^ (d1 / 2 - 1)
          = (d1 / d2) ^ (1 : ℝ) * (d1 / d2) ^ (d1 / 2 - 1) := by rw [Real.rpow_one]
        _ = (d1 / d2) ^ (1 + (d1 / 2 - 1)) := (Real.rpow_add (by positivity) _ _).symm
        _ = (d1 / d2) ^ (d1 / 2) := by congr 1; ring
    have hv_pow : v ^ (d2 / 2 - 1) * (v * v ^ (d1 / 2 - 1)) = v ^ ((d1 + d2) / 2 - 1) := by
      have h1 : v * v ^ (d1 / 2 - 1) = v ^ (d1 / 2) := by
        calc v * v ^ (d1 / 2 - 1) = v ^ (1 : ℝ) * v ^ (d1 / 2 - 1) := by rw [Real.rpow_one]
          _ = v ^ (1 + (d1 / 2 - 1)) := (Real.rpow_add hvpos _ _).symm
          _ = v ^ (d1 / 2) := by congr 1; ring
      rw [h1, ← Real.rpow_add hvpos]; congr 1; ring
    have hexp : Real.exp (-(1 / 2) * v) * Real.exp (-(1 / 2) * ((d1 / d2) * v * t)) =
        Real.exp (-r * v) := by
      rw [← Real.exp_add]; congr 1; dsimp [r]; ring
    calc (1 / 2 : ℝ) ^ (d2 / 2) / Real.Gamma (d2 / 2) *
            (v ^ (d2 / 2 - 1) * Real.exp (-(1 / 2) * v)) *
            (d1 / d2 * v *
              ((1 / 2 : ℝ) ^ (d1 / 2) / Real.Gamma (d1 / 2) *
                ((d1 / d2) ^ (d1 / 2 - 1) * v ^ (d1 / 2 - 1) * t ^ (d1 / 2 - 1) *
                  Real.exp (-(1 / 2) * (d1 / d2 * v * t)))))
        = (((1 / 2 : ℝ) ^ (d1 / 2) * (1 / 2 : ℝ) ^ (d2 / 2)) /
            (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2))) *
            ((d1 / d2) * (d1 / d2) ^ (d1 / 2 - 1)) * t ^ (d1 / 2 - 1) *
            ((v ^ (d2 / 2 - 1) * (v * v ^ (d1 / 2 - 1))) *
              (Real.exp (-(1 / 2) * v) * Real.exp (-(1 / 2) * ((d1 / d2) * v * t)))) := by ring
      _ = C * (v ^ ((d1 + d2) / 2 - 1) * Real.exp (-r * v)) := by
          rw [hr_add, hd_pow, hv_pow, hexp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hfactor,
    lintegral_const_mul _ (by
      exact (measurable_id.pow_const _ |>.mul
        (Real.continuous_exp.measurable.comp (by fun_prop))).ennreal_ofReal),
    lintegral_Ioi_rpow_mul_exp (by linarith) hrpos,
    ← ENNReal.ofReal_mul hCnn]
  congr 1
  unfold fPDF
  rw [ite_eq_left ⟨hd1, hd2, htpos⟩]
  dsimp [C, r]
  have h1t_pos : 0 < 1 + (d1 / d2) * t := by positivity
  have hr_split : ((1 + (d1 / d2) * t) / 2) ^ ((d1 + d2) / 2) =
      (1 + (d1 / d2) * t) ^ ((d1 + d2) / 2) * (1 / 2 : ℝ) ^ ((d1 + d2) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow h1t_pos.le (by norm_num), one_div]
  rw [hr_split, show -(d1 + d2) / 2 = -((d1 + d2) / 2) by ring, Real.rpow_neg h1t_pos.le]
  have hhalf_ne : (1 / 2 : ℝ) ^ ((d1 + d2) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hg1 : Real.Gamma (d1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (d2 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1t_ne : (1 + (d1 / d2) * t) ^ ((d1 + d2) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1t_pos _).ne'
  field_simp [hhalf_ne, hg1, hg2, h1t_ne]

public theorem isProbabilityMeasure_fMeasure {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    IsProbabilityMeasure (fMeasure d1 d2) := by
  have : IsProbabilityMeasure (gammaMeasure (d1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  have : IsProbabilityMeasure (gammaMeasure (d2 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  constructor
  rw [← map_ratio_chiSq_eq_fMeasure hd1 hd2,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- 两独立正态样本的标准化样本方差之比精确服从 `F(n1, n2)`（样本容量 `n1+1, n2+1 ≥ 2`）。 -/
public theorem fPivot_hasLaw_f (n1 n2 : ℕ) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (μ1 μ2 : ℝ) (v1 v2 : ℝ≥0) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    ((Measure.pi (fun _ : Fin (n1 + 1) => gaussianReal μ1 v1)).prod
        (Measure.pi (fun _ : Fin (n2 + 1) => gaussianReal μ2 v2))).map
      (fun p : (Fin (n1 + 1) → ℝ) × (Fin (n2 + 1) → ℝ) =>
        (sampleVar (n1 + 1) p.1 / (v1 : ℝ)) / (sampleVar (n2 + 1) p.2 / (v2 : ℝ))) =
      fMeasure (n1 : ℝ) (n2 : ℝ) := by
  have h1 := varPivot_hasLaw_chiSq n1 hn1 μ1 v1 hv1
  have h2 := varPivot_hasLaw_chiSq n2 hn2 μ2 v2 hv2
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr hn1
  have hn2_pos : (0 : ℝ) < (n2 : ℝ) := Nat.cast_pos.mpr hn2
  have hv1_ne : (v1 : ℝ) ≠ 0 := by exact_mod_cast hv1.ne'
  have hv2_ne : (v2 : ℝ) ≠ 0 := by exact_mod_cast hv2.ne'
  have hcomp :
      (fun p : (Fin (n1 + 1) → ℝ) × (Fin (n2 + 1) → ℝ) =>
        (sampleVar (n1 + 1) p.1 / (v1 : ℝ)) / (sampleVar (n2 + 1) p.2 / (v2 : ℝ))) =
      (fun q : ℝ × ℝ => (q.1 / (n1 : ℝ)) / (q.2 / (n2 : ℝ))) ∘
      (Prod.map
        (fun x : Fin (n1 + 1) → ℝ => (n1 : ℝ) * sampleVar (n1 + 1) x / (v1 : ℝ))
        (fun y : Fin (n2 + 1) → ℝ => (n2 : ℝ) * sampleVar (n2 + 1) y / (v2 : ℝ))) := by
    ext p
    dsimp only [Function.comp_apply, Prod.map]
    field_simp [hn1_pos.ne', hn2_pos.ne', hv1_ne, hv2_ne]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    h1, h2, map_ratio_chiSq_eq_fMeasure hn1_pos hn2_pos]

end awesome_exams.ma212.sampling
