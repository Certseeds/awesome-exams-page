module

public import awesome_exams.ma212.final.y2020_spring.p1_4.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p1_4

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving e μ ν)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y => f (e.symm y)) := by
  refine Measure.ext (fun A hA => ?_)
  rw [MeasureTheory.Measure.map_apply e.measurable hA]
  rw [withDensity_apply _ (hA.preimage e.measurable)]
  rw [withDensity_apply _ hA]
  have hmap_eq : Measure.map e μ = ν := hmp.map_eq
  have hsymm_meas : Measurable e.symm := e.symm.measurable
  let g : β → ℝ≥0∞ := A.indicator (fun y => f (e.symm y))
  have hg : Measurable g := by
    classical
    exact Measurable.ite hA (hf.comp hsymm_meas) measurable_const
  have hLHS : ∫⁻ x in e ⁻¹' A, f x ∂μ = ∫⁻ x, g (e x) ∂μ := by
    rw [← lintegral_indicator (hA.preimage e.measurable)]
    apply lintegral_congr
    intro x
    by_cases hx : e x ∈ A
    · have hx' : x ∈ e ⁻¹' A := hx
      simp [g, Set.indicator, hx, hx']
    · have hx' : x ∉ e ⁻¹' A := hx
      simp [g, Set.indicator, hx, hx']
  have hRHS : ∫⁻ y, g y ∂ν = ∫⁻ y in A, f (e.symm y) ∂ν := by
    change ∫⁻ y, A.indicator (fun y => f (e.symm y)) y ∂ν = _
    rw [lintegral_indicator hA]
  have hmapint : ∫⁻ y, g y ∂ν = ∫⁻ x, g (e x) ∂μ := by
    rw [← hmap_eq]
    exact lintegral_map hg e.measurable
  calc
    ∫⁻ x in e ⁻¹' A, f x ∂μ = ∫⁻ x, g (e x) ∂μ := hLHS
    _ = ∫⁻ y, g y ∂ν := hmapint.symm
    _ = ∫⁻ y in A, f (e.symm y) ∂ν := hRHS

private lemma measurable_prod_gaussianPDF (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    Measurable (fun x : Fin n → ℝ => ∏ i : Fin n, gaussianPDF m v (x i)) := by
  fun_prop

private lemma pi_gaussianReal_eq_withDensity (n : ℕ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal m v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ i : Fin n, gaussianPDF m v (x i)) := by
  induction n with
  | zero =>
      refine Measure.pi_eq (fun s hs => ?_)
      rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin (n + 1), gaussianPDF m v (x i)
      let R : (Fin n → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin n, gaussianPDF m v (x i)
      let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun y => gaussianPDF m v y.1 * R y.2
      have hRmeas : Measurable R := measurable_prod_gaussianPDF n m v
      have hFmeas : Measurable F := measurable_prod_gaussianPDF (n + 1) m v
      have hmap_e : (Measure.pi fun _ : Fin (n + 1) => gaussianReal m v).map e =
          (gaussianReal m v).prod (Measure.pi fun _ : Fin n => gaussianReal m v) := by
        simpa [e] using (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal m v) 0).map_eq
      have hprod : (gaussianReal m v).prod (Measure.pi fun _ : Fin n => gaussianReal m v) =
          (volume.prod volume).withDensity G := by
        rw [ih, gaussianReal_of_var_ne_zero m hv]
        exact prod_withDensity (measurable_gaussianPDF m v) hRmeas
      have hmp_vol := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmap_lhs : (Measure.pi fun _ : Fin (n + 1) => gaussianReal m v).map e =
          (volume.prod volume).withDensity G := by
        rw [hmap_e, hprod]
      have hmap_rhs0 := map_withDensity_measurableEquiv e hmp_vol hFmeas
      have hmap_rhs : ((volume : Measure (Fin (n + 1) → ℝ)).withDensity F).map e =
          (volume.prod volume).withDensity (fun y : ℝ × (Fin n → ℝ) => F (e.symm y)) := by
        simpa [e, F, ← Measure.volume_eq_prod ℝ (Fin n → ℝ)] using hmap_rhs0
      have hFG : ∀ y : ℝ × (Fin n → ℝ), F (e.symm y) = G y := by
        intro y
        simp only [F, G, R, e]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [Fin.prod_univ_succ]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have heq_map : (Measure.pi fun _ : Fin (n + 1) => gaussianReal m v).map e =
          ((volume : Measure (Fin (n + 1) → ℝ)).withDensity F).map e := by
        rw [hmap_lhs, hmap_rhs]
        congr 1
        exact funext fun y => (hFG y).symm
      have := congrArg (fun μ => μ.map e.symm) heq_map
      simpa [F] using this


private abbrev E14 := EuclideanSpace ℝ (Fin 9)

private noncomputable def C14 : ℝ := (Real.sqrt (2 * Real.pi * 9))⁻¹ ^ 9

private noncomputable def gE14 (z : E14) : ℝ := C14 * Real.exp (-‖z‖ ^ 2 / 18)

private lemma prod_gaussianPDFReal_eq (x : Fin 9 → ℝ) :
    (∏ i : Fin 9, gaussianPDFReal (0 : ℝ) (9 : ℝ≥0) (x i)) =
      C14 * Real.exp (-(∑ i : Fin 9, (x i) ^ 2) / 18) := by
  unfold C14 gaussianPDFReal
  rw [Finset.prod_mul_distrib]
  have hconst : (∏ _i : Fin 9, (Real.sqrt (2 * Real.pi * (9 : ℝ≥0)))⁻¹) =
      (Real.sqrt (2 * Real.pi * (9 : ℝ≥0)))⁻¹ ^ 9 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst]
  have harg : ∀ i : Fin 9,
      -(x i - (0 : ℝ)) ^ 2 / (2 * ((9 : ℝ≥0) : ℝ)) = -(x i) ^ 2 / 18 := by
    intro i; norm_num
  simp_rw [harg]
  rw [← Real.exp_sum]
  congr 1
  have hsum : (∑ i : Fin 9, -(x i) ^ 2 / 18) = (-∑ i : Fin 9, (x i) ^ 2) / 18 := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hsum]

private lemma gE14_nonneg (z : E14) : 0 ≤ gE14 z := by
  unfold gE14 C14
  positivity

private lemma measurable_gE14 : Measurable gE14 := by
  unfold gE14
  fun_prop

private lemma finrank_E14 : Module.finrank ℝ E14 = 9 := by
  simp [E14, finrank_euclideanSpace]

private lemma toLp_mu_eq_withDensity :
    (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))).map
      (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)) =
    (volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z)) := by
  let e := MeasurableEquiv.toLp 2 (Fin 9 → ℝ)
  have hμdensity := pi_gaussianReal_eq_withDensity 9 (0 : ℝ) (v := (9 : ℝ≥0)) (by norm_num)
  have hmp : MeasurePreserving e (volume : Measure (Fin 9 → ℝ)) (volume : Measure E14) := by
    -- e = WithLp.toLp 2
    simpa [e, MeasurableEquiv.coe_toLp]
      using PiLp.volume_preserving_toLp (Fin 9)
  have hgmeas : Measurable (fun x : Fin 9 → ℝ => ∏ i : Fin 9, gaussianPDF (0 : ℝ) (9 : ℝ≥0) (x i)) :=
    measurable_prod_gaussianPDF 9 0 9
  rw [hμdensity, map_withDensity_measurableEquiv e hmp hgmeas]
  -- target withDensity pointwise equality
  congr 1
  funext z
  -- left density = product gaussianPDF at e.symm z
  have hsymm_apply : ∀ i : Fin 9, (e.symm z) i = z.ofLp i := by
    intro i
    change (WithLp.ofLp z) i = z.ofLp i
    rfl
  -- convert product of ENNReal.ofReal to ofReal product
  have hprod_ofReal :
      (∏ i : Fin 9, gaussianPDF (0 : ℝ) (9 : ℝ≥0) ((e.symm z) i)) =
        ENNReal.ofReal (∏ i : Fin 9, gaussianPDFReal (0 : ℝ) (9 : ℝ≥0) ((e.symm z) i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg (0 : ℝ) (9 : ℝ≥0) ((e.symm z) i))]
    apply Finset.prod_congr rfl
    intro i hi
    simp [gaussianPDF]
  rw [hprod_ofReal, prod_gaussianPDFReal_eq]
  -- need exp uses norm squared of z
  have hnorm : (∑ i : Fin 9, ((e.symm z) i) ^ 2) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq z]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsymm_apply i]
  rw [hnorm, gE14]

private lemma withDensity_real_eq_integral_of_nonneg
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) {s : Set α} (hs : MeasurableSet s) (hint : IntegrableOn g s μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (g x))).real s = ∫ x in s, g x ∂μ := by
  rw [Measure.real, withDensity_apply _ hs]
  have hlin : ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ =
      ENNReal.ofReal (∫ x in s, g x ∂μ) := by
    exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s) hint
      (ae_of_all _ hg_nn)).symm
  rw [hlin, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => hg_nn x

private lemma ball_real_E14 :
    (volume : Measure E14).real (Metric.ball (0 : E14) 1) =
      Real.sqrt Real.pi ^ 9 / Real.Gamma (9 / 2 + 1) := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal]
  · rfl
  · have hpos : 0 < Real.Gamma (9 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    positivity

private lemma integrableOn_gE_closedBall (R : ℝ) :
    IntegrableOn gE14 (Metric.closedBall (0 : E14) R) (volume : Measure E14) := by
  have hvol : (volume : Measure E14) (Metric.closedBall (0 : E14) R) < ⊤ :=
    measure_closedBall_lt_top
  refine MeasureTheory.IntegrableOn.of_bound hvol (measurable_gE14.aestronglyMeasurable) C14 ?_
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (gE14_nonneg z)]
  unfold gE14
  have hexp : Real.exp (-‖z‖ ^ 2 / 18) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    linarith
  have hC : 0 ≤ C14 := by unfold C14; positivity
  calc C14 * Real.exp (-‖z‖ ^ 2 / 18) ≤ C14 * 1 := mul_le_mul_of_nonneg_left hexp hC
    _ = C14 := mul_one C14

private lemma setIntegral_gE_closedBall (R : ℝ) (hR : 0 ≤ R) :
    ∫ z in Metric.closedBall (0 : E14) R, gE14 z ∂(volume : Measure E14) =
      9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma (9 / 2 + 1)) *
        ∫ y in Set.Ioi (0 : ℝ),
          y ^ (9 - 1) * (if y ≤ R then C14 * Real.exp (-(y ^ 2) / 18) else 0) ∂volume := by
  let fR : ℝ → ℝ := fun y => if y ≤ R then C14 * Real.exp (-(y ^ 2) / 18) else 0
  have hpoint : ∀ z : E14, fR ‖z‖ = (Metric.closedBall (0 : E14) R).indicator gE14 z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : E14) R
    · have hnorm_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Set.indicator_of_mem hz]
      dsimp only [fR]
      rw [if_pos hnorm_le]
      unfold gE14
      rfl
    · have hnorm_gt : ¬ ‖z‖ ≤ R := by
        intro hle
        apply hz
        simpa [Metric.mem_closedBall, dist_zero_right] using hle
      rw [Set.indicator_of_notMem hz]
      dsimp only [fR]
      rw [if_neg hnorm_gt]
  have hset : ∫ z in Metric.closedBall (0 : E14) R, gE14 z ∂(volume : Measure E14) =
      ∫ z, fR ‖z‖ ∂(volume : Measure E14) := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    exact ae_of_all _ fun z => (hpoint z).symm
  rw [hset]
  have hrad := integral_fun_norm_addHaar (μ := (volume : Measure E14)) (f := fR)
  rw [hrad]
  rw [finrank_E14, ball_real_E14]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

private lemma integral_gE_radial_subst (R : ℝ) (hR : 0 ≤ R) :
    ∫ y in Set.Ioi (0 : ℝ),
        y ^ (9 - 1) * (if y ≤ R then C14 * Real.exp (-(y ^ 2) / 18) else 0) ∂volume =
      ∫ w in Set.Ioi (0 : ℝ),
        (if w ≤ R ^ 2 then (1 / 2 : ℝ) * C14 * w ^ ((7 : ℝ) / 2) *
          Real.exp (-w / 18) else 0) ∂volume := by
  let g : ℝ → ℝ := fun w =>
    if w ≤ R ^ 2 then (1 / 2 : ℝ) * C14 * w ^ ((7 : ℝ) / 2) *
      Real.exp (-w / 18) else 0
  have hsub' : ∫ x in Set.Ioi (0 : ℝ), (2 * x) * g (x ^ 2) = ∫ y in Set.Ioi (0 : ℝ), g y := by
    have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num)
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_natCast] using h
  rw [← hsub']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hypos : 0 < y := hy
  have hsqpow : (y ^ 2) ^ ((7 : ℝ) / 2) = y ^ 7 := by
    have hy2r : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
    have h := Real.rpow_mul (le_of_lt hypos) (2 : ℝ) ((7 : ℝ) / 2)
    calc
      (y ^ 2) ^ ((7 : ℝ) / 2) = (y ^ (2 : ℝ)) ^ ((7 : ℝ) / 2) := by rw [hy2r]
      _ = y ^ ((2 : ℝ) * ((7 : ℝ) / 2)) := h.symm
      _ = y ^ (7 : ℝ) := by norm_num
      _ = y ^ 7 := Real.rpow_natCast y 7
  by_cases hle : y ≤ R
  · have hy2le : y ^ 2 ≤ R ^ 2 := by
      nlinarith [hypos, hR, hle]
    dsimp only [g]
    simp only [hle, hy2le, if_true, smul_eq_mul, hsqpow]
    have h91 : (9 - 1 : ℕ) = 8 := by norm_num
    rw [h91]
    ring
  · have hyR : R < y := lt_of_not_ge hle
    have hy2gt : ¬ y ^ 2 ≤ R ^ 2 := by
      intro hle2
      nlinarith [hypos, hR, hyR]
    dsimp only [g]
    simp [hle, hy2gt, smul_eq_mul]

private lemma sqrt_pi_pow_nine : Real.sqrt Real.pi ^ 9 = Real.pi ^ ((9 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast (Real.pi ^ ((1 : ℝ) / 2)) 9]
  simp only [Nat.cast_ofNat]
  rw [← Real.rpow_mul Real.pi_pos.le ((1 : ℝ) / 2) (9 : ℝ)]
  norm_num

private lemma C14_eq_rpow : C14 = (18 * Real.pi) ^ (-((9 : ℝ) / 2)) := by
  unfold C14
  have hbase : 2 * Real.pi * 9 = 18 * Real.pi := by ring
  rw [hbase, Real.sqrt_eq_rpow]
  have h18 : 0 ≤ 18 * Real.pi := by positivity
  have hinvpow : ((18 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ ^ 9 =
      (((18 * Real.pi) ^ ((1 : ℝ) / 2)) ^ 9)⁻¹ := by rw [inv_pow]
  rw [hinvpow]
  rw [← Real.rpow_natCast ((18 * Real.pi) ^ ((1 : ℝ) / 2)) 9]
  simp only [Nat.cast_ofNat]
  rw [← Real.rpow_mul h18 ((1 : ℝ) / 2) (9 : ℝ)]
  norm_num
  rw [Real.rpow_neg h18]

private lemma gamma_nine_half_add_one :
    Real.Gamma ((9 : ℝ) / 2 + 1) = ((9 : ℝ) / 2) * Real.Gamma ((9 : ℝ) / 2) := by
  exact Real.Gamma_add_one (by norm_num : ((9 : ℝ) / 2) ≠ 0)

private lemma coef_radial :
    9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma ((9 : ℝ) / 2 + 1)) *
      ((1 / 2 : ℝ) * C14) =
      (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2) := by
  rw [sqrt_pi_pow_nine, C14_eq_rpow, gamma_nine_half_add_one]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h18r : (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) = ((18 : ℝ) ^ ((9 : ℝ) / 2))⁻¹ := by
    have : (1 / 18 : ℝ) = (18 : ℝ)⁻¹ := by norm_num
    rw [this, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 18)]
  rw [h18r]
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 18) hpi_pos.le]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 18), Real.rpow_neg hpi_pos.le]
  have hgamma_pos : 0 < Real.Gamma ((9 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h9 : (9 : ℝ) / 2 ≠ 0 := by norm_num
  have hpirpow_pos : 0 < Real.pi ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hpi_pos _
  field_simp [hgamma_pos.ne', h9, hpirpow_pos.ne']

private lemma gammaPDFReal_918_nonpos {w : ℝ} (hw : w ≤ 0) :
    gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w = 0 := by
  unfold gammaPDFReal
  by_cases h0 : w = 0
  · subst w
    have hpow : (0 : ℝ) ^ (((9 : ℝ) / 2) - 1) = 0 := by
      rw [Real.zero_rpow]
      norm_num
    simp [hpow]
  · have hneg : w < 0 := lt_of_le_of_ne hw h0
    rw [if_neg (not_le_of_gt hneg)]

private lemma radial_integrand_eq_gammaPDFReal {w : ℝ} (hw : 0 < w) :
    9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma ((9 : ℝ) / 2 + 1)) *
        ((1 / 2 : ℝ) * C14 * w ^ ((7 : ℝ) / 2) * Real.exp (-w / 18)) =
      gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w := by
  let D : ℝ := 9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma ((9 : ℝ) / 2 + 1))
  have hcoef : D * ((1 / 2 : ℝ) * C14) =
      (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2) := by
    dsimp only [D]
    exact coef_radial
  calc
    9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma ((9 : ℝ) / 2 + 1)) *
        ((1 / 2 : ℝ) * C14 * w ^ ((7 : ℝ) / 2) * Real.exp (-w / 18))
        = (D * ((1 / 2 : ℝ) * C14)) * w ^ ((7 : ℝ) / 2) * Real.exp (-w / 18) := by
          dsimp only [D]; ring
    _ = ((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
          w ^ ((7 : ℝ) / 2) * Real.exp (-w / 18) := by rw [hcoef]
    _ = gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w := by
      unfold gammaPDFReal
      rw [if_pos hw.le]
      have hsub : ((9 : ℝ) / 2 - 1) = (7 : ℝ) / 2 := by norm_num
      rw [hsub]
      have hexp : -(1 / 18 * w) = -w / 18 := by ring
      rw [hexp]

private lemma setIntegral_gamma_Iic (x : ℝ) (hx : 0 ≤ x) :
    ∫ w in Set.Iic x, gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w ∂volume =
      ∫ w in Set.Ioi (0 : ℝ),
        (if w ≤ x then gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w else 0) ∂volume := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  by_cases hw : 0 < w
  · by_cases hle : w ≤ x
    · simp [Set.indicator, hw, hle]
    · simp [Set.indicator, hw, hle]
  · have hwle : w ≤ x := by linarith
    have hg0 : gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w = 0 :=
      gammaPDFReal_918_nonpos (le_of_not_gt hw)
    simp [Set.indicator, hw, hwle]
    simpa using hg0

private lemma real_map_normSq_Iic_nonneg (x : ℝ) (hx : 0 ≤ x) :
    (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)).real (Set.Iic x) =
      (gammaMeasure ((9 : ℝ) / 2) (1 / 18)).real (Set.Iic x) := by
  have hmeasW : Measurable (fun z : E14 => ‖z‖ ^ 2) := by fun_prop
  rw [map_measureReal_apply hmeasW measurableSet_Iic]
  let R : ℝ := Real.sqrt x
  have hR : 0 ≤ R := Real.sqrt_nonneg x
  have hpre : (fun z : E14 => ‖z‖ ^ 2) ⁻¹' Set.Iic x =
      Metric.closedBall (0 : E14) R := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right,
      Set.mem_setOf_eq]
    rw [Real.le_sqrt (norm_nonneg z) hx]
  rw [hpre]
  rw [withDensity_real_eq_integral_of_nonneg gE14_nonneg measurableSet_closedBall
    (integrableOn_gE_closedBall R)]
  rw [setIntegral_gE_closedBall R hR]
  rw [integral_gE_radial_subst R hR]
  have hR2 : R ^ 2 = x := Real.sq_sqrt hx
  rw [hR2]
  have hgamma_prob : IsProbabilityMeasure (gammaMeasure ((9 : ℝ) / 2) (1 / 18)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hcdf : (gammaMeasure ((9 : ℝ) / 2) (1 / 18)).real (Set.Iic x) =
      ∫ w in Set.Iic x, gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w ∂volume := by
    have h := cdf_gammaMeasure_eq_integral (a := ((9 : ℝ) / 2)) (r := (1 / 18 : ℝ))
      (by norm_num) (by norm_num) x
    rwa [cdf_eq_real] at h
  rw [hcdf, setIntegral_gamma_Iic x hx]
  let D : ℝ := 9 * (Real.sqrt Real.pi ^ 9 / Real.Gamma ((9 : ℝ) / 2 + 1))
  change D * ∫ w in Set.Ioi (0 : ℝ),
      (if w ≤ x then (1 / 2 : ℝ) * C14 * w ^ ((7 : ℝ) / 2) *
        Real.exp (-w / 18) else 0) ∂volume =
    ∫ w in Set.Ioi (0 : ℝ),
      (if w ≤ x then gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w else 0) ∂volume
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  dsimp only
  have hwpos : 0 < w := hw
  by_cases hle : w ≤ x
  · rw [if_pos hle, if_pos hle]
    have h := radial_integrand_eq_gammaPDFReal (w := w) hwpos
    dsimp only [D]
    exact h
  · rw [if_neg hle, if_neg hle]
    simp

private lemma withDensity_gE_singleton_zero (z0 : E14) :
    ((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))) {z0} = 0 := by
  rw [withDensity_apply _ (measurableSet_singleton z0)]
  have hrestrict : (volume : Measure E14).restrict ({z0} : Set E14) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  change (∫⁻ z, ENNReal.ofReal (gE14 z) ∂((volume : Measure E14).restrict {z0})) = 0
  rw [hrestrict, lintegral_zero_measure]

private lemma withDensity_gE_real_singleton_zero (z0 : E14) :
    ((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).real {z0} = 0 := by
  rw [Measure.real, withDensity_gE_singleton_zero z0, ENNReal.toReal_zero]

private lemma real_map_normSq_Iic_nonpos (x : ℝ) (hx : x ≤ 0) :
    (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)).real (Set.Iic x) =
      (gammaMeasure ((9 : ℝ) / 2) (1 / 18)).real (Set.Iic x) := by
  have hmeasW : Measurable (fun z : E14 => ‖z‖ ^ 2) := by fun_prop
  rw [map_measureReal_apply hmeasW measurableSet_Iic]
  have hsub : (fun z : E14 => ‖z‖ ^ 2) ⁻¹' Set.Iic x ⊆ ({0} : Set E14) := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq] at hz
    have hnonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have hle0 : ‖z‖ ^ 2 ≤ 0 := le_trans hz hx
    have hsq0 : ‖z‖ ^ 2 = 0 := le_antisymm hle0 hnonneg
    have hn0 : ‖z‖ = 0 := by
      exact sq_eq_zero_iff.mp hsq0
    have hz0 : z = 0 := norm_eq_zero.mp hn0
    simp [hz0]
  have hsingle : ((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).real
      ({0} : Set E14) = 0 := withDensity_gE_real_singleton_zero (0 : E14)
  have hsingle_top : ((volume : Measure E14).withDensity
      (fun z => ENNReal.ofReal (gE14 z))) ({0} : Set E14) ≠ ∞ := by
    rw [withDensity_gE_singleton_zero (0 : E14)]
    simp
  have hleft0 : (((volume : Measure E14).withDensity
      (fun z => ENNReal.ofReal (gE14 z))).real) ((fun z : E14 => ‖z‖ ^ 2) ⁻¹' Set.Iic x) = 0 :=
    measureReal_mono_null hsub hsingle hsingle_top
  rw [hleft0]
  have hgamma_prob : IsProbabilityMeasure (gammaMeasure ((9 : ℝ) / 2) (1 / 18)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hcdf : (gammaMeasure ((9 : ℝ) / 2) (1 / 18)).real (Set.Iic x) =
      ∫ w in Set.Iic x, gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w ∂volume := by
    have h := cdf_gammaMeasure_eq_integral (a := ((9 : ℝ) / 2)) (r := (1 / 18 : ℝ))
      (by norm_num) (by norm_num) x
    rwa [cdf_eq_real] at h
  rw [hcdf]
  rw [setIntegral_eq_zero_of_forall_eq_zero]
  intro w hw
  exact gammaPDFReal_918_nonpos (le_trans hw hx)

private lemma real_map_normSq_Iic (x : ℝ) :
    (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)).real (Set.Iic x) =
      (gammaMeasure ((9 : ℝ) / 2) (1 / 18)).real (Set.Iic x) := by
  by_cases hx : 0 ≤ x
  · exact real_map_normSq_Iic_nonneg x hx
  · exact real_map_normSq_Iic_nonpos x (le_of_not_ge hx)

private lemma withDensity_gE_map_normSq_eq_pi :
    (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)) =
      (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))).map
        (fun x : Fin 9 → ℝ => ∑ i : Fin 9, (x i) ^ 2) := by
  let e := MeasurableEquiv.toLp 2 (Fin 9 → ℝ)
  have hμ : (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))).map e =
      (volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z)) := by
    simpa [e, E14] using toLp_mu_eq_withDensity
  rw [← hμ]
  rw [Measure.map_map (by fun_prop : Measurable (fun z : E14 => ‖z‖ ^ 2)) e.measurable]
  congr 1
  funext x
  rw [Function.comp_apply]
  rw [EuclideanSpace.real_norm_sq_eq (e x)]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

private lemma map_normSq_eq_gammaMeasure :
    (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)) =
      gammaMeasure ((9 : ℝ) / 2) (1 / 18) := by
  have hmap_pi := withDensity_gE_map_normSq_eq_pi
  have hprob : IsProbabilityMeasure
      (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2)) := by
    rw [hmap_pi]
    infer_instance
  have hprob_gamma : IsProbabilityMeasure (gammaMeasure ((9 : ℝ) / 2) (1 / 18)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  apply Measure.ext_of_Iic
  intro x
  have hreal := real_map_normSq_Iic x
  rw [← ofReal_measureReal (μ :=
      (((volume : Measure E14).withDensity (fun z => ENNReal.ofReal (gE14 z))).map
        (fun z : E14 => ‖z‖ ^ 2))) (s := Set.Iic x),
    ← ofReal_measureReal (μ := gammaMeasure ((9 : ℝ) / 2) (1 / 18))
      (s := Set.Iic x)]
  rw [hreal]

private lemma lintegral_comp_mul_left_of_pos {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, f (a * x) ∂(volume : Measure ℝ) =
      ENNReal.ofReal a⁻¹ * ∫⁻ x, f x ∂(volume : Measure ℝ) := by
  have hmap : Measure.map (fun x : ℝ => a * x) (volume : Measure ℝ) =
      ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (E := ℝ) (r := a) ha.ne'
    simpa [Module.finrank_self, abs_of_pos (inv_pos.mpr ha), smul_eq_mul] using h
  have hmapint : ∫⁻ y, f y ∂(Measure.map (fun x : ℝ => a * x) (volume : Measure ℝ)) =
      ∫⁻ x, f (a * x) ∂(volume : Measure ℝ) :=
    lintegral_map hf (by fun_prop : Measurable (fun x : ℝ => a * x))
  rw [hmap, lintegral_smul_measure] at hmapint
  rw [← hmapint]
  simp

private noncomputable def tDensity14Test (u : ℝ) : ℝ :=
  Real.Gamma 5 / (Real.sqrt (9 * Real.pi) * Real.Gamma ((9 : ℝ) / 2)) /
    (1 + u ^ 2 / 9) ^ (5 : ℕ)

private lemma gamma_gauss_integrand_factor (u w : ℝ) (hw : 0 < w) :
    gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
        gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) =
      (((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
          (Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹) *
        (w ^ ((5 : ℝ) - 1) * Real.exp (-(((9 + u ^ 2) / 162) * w))) := by
  have hwpos : 0 < w := hw
  unfold gammaPDFReal gaussianPDFReal
  rw [if_pos hw.le]
  have hsqrt_sq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw.le
  have hsqrt_rpow : Real.sqrt w = w ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow w
  have hsqgauss : (u * Real.sqrt w - (0 : ℝ)) ^ 2 = u ^ 2 * w := by
    rw [sub_zero]
    calc (u * Real.sqrt w) ^ 2 = u ^ 2 * (Real.sqrt w) ^ 2 := by ring
      _ = u ^ 2 * w := by rw [hsqrt_sq]
  have hden2 : 2 * ((81 : ℝ≥0) : ℝ) = 162 := by norm_num
  rw [hsqgauss, hden2]
  have hpow : w ^ (((9 : ℝ) / 2) - 1) * w ^ ((1 : ℝ) / 2) = w ^ ((5 : ℝ) - 1) := by
    rw [← Real.rpow_add hw]
    congr 1
    norm_num
  have hexp : Real.exp (-w / 18) * Real.exp (-(u ^ 2 * w) / 162) =
      Real.exp (-(((9 + u ^ 2) / 162) * w)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hsqrt_rpow]
  have harg : -(1 / 18 * w) = -w / 18 := by ring
  rw [harg]
  have hrearr :
      (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2) *
          w ^ (((9 : ℝ) / 2) - 1) * Real.exp (-w / 18) * w ^ ((1 : ℝ) / 2) *
          ((Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹ *
            Real.exp (-(u ^ 2 * w) / 162)) =
        ((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
          (Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹ *
          (w ^ (((9 : ℝ) / 2) - 1) * w ^ ((1 : ℝ) / 2)) *
          (Real.exp (-w / 18) * Real.exp (-(u ^ 2 * w) / 162)) := by
    ring
  rw [hrearr, hpow, hexp]
  exact (mul_assoc (((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
    (Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹) (w ^ ((5 : ℝ) - 1))
    (Real.exp (-(((9 + u ^ 2) / 162) * w))))

private lemma sqrt_162pi_eq : Real.sqrt (2 * Real.pi * (81 : ℝ)) =
    3 * Real.sqrt 2 * Real.sqrt (9 * Real.pi) := by
  have h162 : (2 * Real.pi * (81 : ℝ)) = (3 * Real.sqrt 2 * Real.sqrt (9 * Real.pi)) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq9 : (Real.sqrt (9 * Real.pi)) ^ 2 = 9 * Real.pi :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hsq2, hsq9]
    norm_num
    ring
  rw [h162]
  refine Real.sqrt_sq ?_
  positivity

private lemma sqrt_18_eq : Real.sqrt 18 = 3 * Real.sqrt 2 := by
  have h : (18 : ℝ) = (3 * Real.sqrt 2) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, hsq2]
    norm_num
  rw [h]
  refine Real.sqrt_sq ?_
  positivity

private lemma integral_gamma_gauss_eq_tDensity (u : ℝ) :
    ∫ w in Set.Ioi (0 : ℝ), gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
        gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) ∂volume =
      tDensity14Test u := by
  let C : ℝ := ((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
    (Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹
  let r : ℝ := (9 + u ^ 2) / 162
  have hr : 0 < r := by dsimp [r]; positivity
  have hcongr : Set.EqOn
      (fun w : ℝ => gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
        gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w))
      (fun w : ℝ => C * (w ^ ((5 : ℝ) - 1) * Real.exp (-(r * w)))) (Set.Ioi 0) := by
    intro w hw
    have h := gamma_gauss_integrand_factor u w hw
    dsimp [C, r]
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  change ∫ w in Set.Ioi (0 : ℝ), C * (w ^ ((5 : ℝ) - 1) * Real.exp (-(r * w))) ∂volume = _
  rw [integral_const_mul]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (5 : ℝ)) (r := r) (by norm_num) hr]
  dsimp [C, r, tDensity14Test]
  -- algebra
  have hsqrtpos1 : Real.sqrt (2 * Real.pi * (81 : ℝ≥0)) ≠ 0 := by positivity
  have hsqrt9pos : Real.sqrt (9 * Real.pi) ≠ 0 := by positivity
  have hgamma_pos : 0 < Real.Gamma ((9 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqr162 := sqrt_162pi_eq
  have hsqr18 := sqrt_18_eq
  have hgamma5 : Real.Gamma 5 = 24 := by
    have hfact : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    calc
      Real.Gamma 5 = Real.Gamma ((4 : ℕ) + 1) := by congr 1; norm_num
      _ = ((Nat.factorial 4 : ℕ) : ℝ) := Real.Gamma_nat_eq_factorial 4
      _ = 24 := hfact
  -- replace (1 / ((9+u^2)/162))^5
  have hr_inv : (1 / ((9 + u ^ 2) / 162)) = 18 * (1 + u ^ 2 / 9)⁻¹ := by
    field_simp
    ring
  have hcancel : (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) * (18 : ℝ) ^ 5 = Real.sqrt 18 := by
    have hneg : (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) = (18 : ℝ) ^ (-((9 : ℝ) / 2)) := by
      have : (1 / 18 : ℝ) = (18 : ℝ)⁻¹ := by norm_num
      rw [this, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 18), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 18)]
    rw [hneg, ← Real.rpow_natCast (18 : ℝ) 5, ← Real.rpow_add (by norm_num : (0 : ℝ) < 18)]
    norm_num
    exact (Real.sqrt_eq_rpow 18).symm
  have hA18 : (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) * (18 : ℝ) ^ 5 = 3 * Real.sqrt 2 := by
    rw [hcancel, sqrt_18_eq]
  rw [hsqr162, hgamma5, hr_inv]
  set t : ℝ := 1 + u ^ 2 / 9 with htdef
  have htpos : 0 < t := by
    rw [htdef]
    positivity
  have ht_ne : t ≠ 0 := htpos.ne'
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 18) (le_of_lt (inv_pos.mpr htpos))]
  rw [Real.inv_rpow htpos.le]
  have hrearr :
      (1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2) *
          (3 * Real.sqrt 2 * Real.sqrt (9 * Real.pi))⁻¹ *
          ((18 : ℝ) ^ 5 * (t ^ 5)⁻¹ * 24) =
        ((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) * (18 : ℝ) ^ 5) *
          (3 * Real.sqrt 2 * Real.sqrt (9 * Real.pi))⁻¹ *
          (24 * (Real.Gamma ((9 : ℝ) / 2))⁻¹) * (t ^ 5)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  simp only [Real.rpow_ofNat]
  rw [hrearr, hA18]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hsq2pos : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt9pos, hgamma_pos.ne', ht_ne, hsq2pos]

private lemma integrableOn_gamma_gauss_Ioi (u : ℝ) :
    IntegrableOn (fun w : ℝ => gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
        gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) (Set.Ioi (0 : ℝ)) volume := by
  let C : ℝ := ((1 / 18 : ℝ) ^ ((9 : ℝ) / 2) / Real.Gamma ((9 : ℝ) / 2)) *
    (Real.sqrt (2 * Real.pi * (81 : ℝ≥0)))⁻¹
  let r : ℝ := (9 + u ^ 2) / 162
  have hr : 0 < r := by dsimp [r]; positivity
  have hbase : IntegrableOn (fun w : ℝ => w ^ ((4 : ℝ)) * Real.exp (-(r * w)))
      (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (4 : ℝ)) (b := r)
      (by norm_num) (by norm_num) hr
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro w hw
    dsimp only
    rw [Real.rpow_one, neg_mul]
  have hC : IntegrableOn (fun w : ℝ => C * (w ^ ((4 : ℝ)) * Real.exp (-(r * w))))
      (Set.Ioi (0 : ℝ)) volume := hbase.const_mul C
  refine MeasureTheory.IntegrableOn.congr_fun hC ?_ measurableSet_Ioi
  intro w hw
  have hfac := gamma_gauss_integrand_factor u w hw
  dsimp only [C, r]
  have hfac' : gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
      gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) =
      C * (w ^ ((4 : ℝ)) * Real.exp (-(r * w))) := by
    rw [hfac]
    congr 2
    norm_num
  exact hfac'.symm

private lemma lintegral_gamma_gauss_eq_ofReal_tDensity (u : ℝ) :
    (∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
          gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume) =
      ENNReal.ofReal (tDensity14Test u) := by
  have hint := integrableOn_gamma_gauss_Ioi u
  have hnn : ∀ w : ℝ, 0 ≤ gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
      gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) := by
    intro w
    exact mul_nonneg (mul_nonneg
      (gammaPDFReal_nonneg (a := ((9 : ℝ) / 2)) (r := (1 / 18 : ℝ)) (by norm_num) (by norm_num) w)
      (Real.sqrt_nonneg w)) (gaussianPDFReal_nonneg (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  rw [integral_gamma_gauss_eq_tDensity u]

private lemma inner_lintegral_for_A {A : Set ℝ} (hA : MeasurableSet A) (w : ℝ) :
    (∫⁻ s in (fun s : ℝ => s / Real.sqrt w) ⁻¹' A,
        ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) ∂volume) =
      (if 0 < w then
        ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
          ENNReal.ofReal (Real.sqrt w) *
          (∫⁻ u in A,
            ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume)
       else 0) := by
  classical
  let B : Set ℝ := (fun s : ℝ => s / Real.sqrt w) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (by fun_prop : Measurable (fun s : ℝ => s / Real.sqrt w))
  change (∫⁻ s in B,
        ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) ∂volume) = _
  rw [← lintegral_indicator hB]
  change (∫⁻ s : ℝ,
      (if s / Real.sqrt w ∈ A then
        ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) else 0) ∂volume) = _
  by_cases hw : 0 < w
  · let a : ℝ := Real.sqrt w
    have ha : 0 < a := Real.sqrt_pos_of_pos hw
    let F : ℝ → ℝ≥0∞ := fun s =>
      if s / a ∈ A then ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s) else 0
    have hgS_meas : Measurable (fun s : ℝ => ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s)) :=
      (measurable_gaussianPDFReal (0 : ℝ) (81 : ℝ≥0)).ennreal_ofReal
    have hdiv_meas : Measurable (fun s : ℝ => s / a) := by fun_prop
    have hFmeas : Measurable F := by
      dsimp only [F]
      exact Measurable.ite (hA.preimage hdiv_meas) hgS_meas measurable_const
    have hpoint : ∀ s : ℝ,
        (if s / Real.sqrt w ∈ A then
          ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
            gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) else 0) =
        ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) * F s := by
      intro s
      dsimp only [F, a]
      by_cases hs : s / Real.sqrt w ∈ A
      · rw [if_pos hs, if_pos hs]
        rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg (0 : ℝ) (81 : ℝ≥0) s)]
        rw [mul_comm]
      · rw [if_neg hs, if_neg hs, mul_zero]
    rw [show (fun s : ℝ => if s / Real.sqrt w ∈ A then
          ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
            gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) else 0) =
        fun s => ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) * F s
        from funext hpoint]
    rw [lintegral_const_mul'' _ hFmeas.aemeasurable]
    rw [if_pos hw]
    have hscale := lintegral_comp_mul_left_of_pos hFmeas ha
    have hore : ∫⁻ s : ℝ, F s ∂volume = ENNReal.ofReal a * ∫⁻ u : ℝ, F (a * u) ∂volume := by
      rw [hscale, ← mul_assoc]
      have hcancel : ENNReal.ofReal a * ENNReal.ofReal a⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
      rw [hcancel, one_mul]
    rw [hore]
    have hFcomp : ∫⁻ u : ℝ, F (a * u) ∂volume =
        ∫⁻ u in A, ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (a * u)) ∂volume := by
      have hpt : ∀ u : ℝ, F (a * u) =
          if u ∈ A then ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (a * u)) else 0 := by
        intro u
        dsimp only [F]
        have hcond : (a * u) / a ∈ A ↔ u ∈ A := by
          have hcalc : (a * u) / a = u := by field_simp [ha.ne']
          rw [hcalc]
        by_cases hu : u ∈ A
        · have hcond' : (a * u) / a ∈ A := hcond.mpr hu
          rw [if_pos hcond', if_pos hu]
        · have hcond' : ¬(a * u) / a ∈ A := fun hh => hu (hcond.mp hh)
          rw [if_neg hcond', if_neg hu]
      calc
        ∫⁻ u : ℝ, F (a * u) ∂volume =
            ∫⁻ u : ℝ, (if u ∈ A then
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (a * u)) else 0) ∂volume := by
          apply lintegral_congr; intro u; exact hpt u
        _ = ∫⁻ u in A,
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (a * u)) ∂volume := by
          change (∫⁻ u : ℝ,
            A.indicator (fun u => ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (a * u))) u
            ∂volume) = _
          rw [lintegral_indicator hA]
    rw [hFcomp]
    dsimp only [a]
    ring_nf
  · have hwle : w ≤ 0 := le_of_not_gt hw
    have hgW0 : gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w = 0 :=
      gammaPDFReal_918_nonpos hwle
    rw [if_neg hw]
    have hzero : (fun s : ℝ => if s / Real.sqrt w ∈ A then
          ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
            gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) else 0) = fun _ => 0 := by
      funext s
      by_cases hs : s / Real.sqrt w ∈ A
      · rw [if_pos hs, hgW0, mul_zero, ENNReal.ofReal_zero]
      · rw [if_neg hs]
    rw [hzero]
    simp

private lemma ofReal_mul_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c =
      ENNReal.ofReal (a * b * c) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb)]

private noncomputable def tMeasure14Test : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tDensity14Test x))

private lemma map_ratio_product_eq_tMeasure :
    (((gaussianReal (0 : ℝ) (81 : ℝ≥0)).prod
        (gammaMeasure ((9 : ℝ) / 2) (1 / 18))).map
      (fun q : ℝ × ℝ => q.1 / Real.sqrt q.2)) = tMeasure14Test := by
  classical
  let μSW : Measure (ℝ × ℝ) :=
    (gaussianReal (0 : ℝ) (81 : ℝ≥0)).prod (gammaMeasure ((9 : ℝ) / 2) (1 / 18))
  have hratio_meas : Measurable (fun q : ℝ × ℝ => q.1 / Real.sqrt q.2) := by fun_prop
  have hgS_meas : Measurable (gaussianPDF (0 : ℝ) (81 : ℝ≥0)) :=
    measurable_gaussianPDF (0 : ℝ) (81 : ℝ≥0)
  have hgW_meas : Measurable (gammaPDF ((9 : ℝ) / 2) (1 / 18)) := by
    exact (measurable_gammaPDFReal ((9 : ℝ) / 2) (1 / 18)).ennreal_ofReal
  have hprodDensity : μSW = (volume.prod volume).withDensity
      (fun q : ℝ × ℝ => ENNReal.ofReal
        (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) q.1 *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) q.2)) := by
    dsimp only [μSW]
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (81 : ℝ≥0) ≠ 0)]
    unfold gammaMeasure
    rw [prod_withDensity hgS_meas hgW_meas]
    congr 1
    funext q
    simp only [gaussianPDF_def]
    unfold gammaPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg (0 : ℝ) (81 : ℝ≥0) q.1)]
  ext A hA
  rw [MeasureTheory.Measure.map_apply hratio_meas hA]
  change μSW ((fun q : ℝ × ℝ => q.1 / Real.sqrt q.2) ⁻¹' A) = tMeasure14Test A
  rw [hprodDensity]
  have hpre : MeasurableSet ((fun q : ℝ × ℝ => q.1 / Real.sqrt q.2) ⁻¹' A) :=
    hA.preimage hratio_meas
  rw [withDensity_apply _ hpre]
  rw [← lintegral_indicator hpre]
  let hjointR : ℝ × ℝ → ℝ := fun q =>
    gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) q.1 *
      gammaPDFReal ((9 : ℝ) / 2) (1 / 18) q.2
  let FA : ℝ × ℝ → ℝ≥0∞ :=
    ((fun q : ℝ × ℝ => q.1 / Real.sqrt q.2) ⁻¹' A).indicator
      (fun q => ENNReal.ofReal (hjointR q))
  change (∫⁻ q : ℝ × ℝ, FA q ∂(volume.prod volume)) = tMeasure14Test A
  -- rewrite via lintegral_prod_symm
  have hFA_meas : Measurable FA := by
    dsimp only [FA, hjointR]
    have hreal_meas : Measurable (fun q : ℝ × ℝ =>
        gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) q.1 *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) q.2) := by
      exact (measurable_gaussianPDFReal (0 : ℝ) (81 : ℝ≥0)).comp measurable_fst |>.mul
        ((measurable_gammaPDFReal ((9 : ℝ) / 2) (1 / 18)).comp measurable_snd)
    exact hreal_meas.ennreal_ofReal.indicator hpre
  rw [lintegral_prod_symm FA hFA_meas.aemeasurable]
  -- now ∫ w, ∫ s
  have hinner_eval : ∀ w : ℝ,
      (∫⁻ s : ℝ, FA (s, w) ∂volume) =
        (∫⁻ s in (fun s : ℝ => s / Real.sqrt w) ⁻¹' A,
          ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
            gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) ∂volume) := by
    intro w
    have hpb : MeasurableSet ((fun s : ℝ => s / Real.sqrt w) ⁻¹' A) :=
      hA.preimage (by fun_prop : Measurable (fun s : ℝ => s / Real.sqrt w))
    change (∫⁻ s : ℝ,
      ((fun s : ℝ => s / Real.sqrt w) ⁻¹' A).indicator
        (fun s => ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) s *
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w)) s ∂volume) = _
    rw [lintegral_indicator hpb]
  simp_rw [hinner_eval]
  simp_rw [inner_lintegral_for_A hA]
  -- evaluate outer by swapping via Tonelli and using lintegral_gamma_gauss
  let K : ℝ → ℝ → ℝ≥0∞ := fun w u =>
    if 0 < w then (if u ∈ A then
      ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) *
        gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w) else 0) else 0
  have hK_eq : ∀ w : ℝ,
      (if 0 < w then
        ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
          ENNReal.ofReal (Real.sqrt w) *
          (∫⁻ u in A,
            ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume)
       else 0) = ∫⁻ u : ℝ, K w u ∂volume := by
    intro w
    by_cases hw : 0 < w
    · rw [if_pos hw]
      -- pull constants inside integral and build K
      have hfun : ∀ u : ℝ,
          ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
            ENNReal.ofReal (Real.sqrt w) *
            (if u ∈ A then
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) else 0) =
          K w u := by
        intro u
        dsimp only [K]
        rw [if_pos hw]
        by_cases hu : u ∈ A
        · rw [if_pos hu, if_pos hu]
          have hgw_nn : 0 ≤ gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w :=
            gammaPDFReal_nonneg (a := ((9 : ℝ) / 2)) (r := (1 / 18 : ℝ))
              (by norm_num) (by norm_num) w
          have hgs_nn : 0 ≤ gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w) :=
            gaussianPDFReal_nonneg (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)
          have hsqrt_nn : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
          rw [ofReal_mul_three hgw_nn hsqrt_nn hgs_nn]
          congr 1
          ring
        · rw [if_neg hu, if_neg hu, mul_zero]
      -- rewrite integral as constant * set integral
      have hif_meas : AEMeasurable (fun u : ℝ =>
          if u ∈ A then
            ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) else 0)
          volume := by
        have hm : Measurable (fun u : ℝ =>
            if u ∈ A then
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) else 0) := by
          refine Measurable.ite hA ?_ measurable_const
          exact (measurable_gaussianPDFReal (0 : ℝ) (81 : ℝ≥0)).ennreal_ofReal.comp (by fun_prop)
        exact hm.aemeasurable
      have hconst : (∫⁻ u : ℝ,
          ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
            ENNReal.ofReal (Real.sqrt w) *
            (if u ∈ A then
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) else 0)
          ∂volume) =
          ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
            ENNReal.ofReal (Real.sqrt w) *
            (∫⁻ u in A,
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume) := by
        let r0 : ℝ≥0∞ := ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w) *
          ENNReal.ofReal (Real.sqrt w)
        change (∫⁻ u : ℝ, r0 *
          (if u ∈ A then
            ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) else 0)
          ∂volume) = r0 *
            (∫⁻ u in A,
              ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume)
        rw [lintegral_const_mul'' r0 hif_meas]
        congr 1
        change (∫⁻ u : ℝ, A.indicator
          (fun u => ENNReal.ofReal (gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w))) u ∂volume) = _
        rw [lintegral_indicator hA]
      rw [← hconst]
      apply lintegral_congr
      intro u
      exact hfun u
    · rw [if_neg hw]
      -- K w u =0 for all u when ¬0<w
      have : K w = fun _ => 0 := by
        funext u
        dsimp only [K]
        rw [if_neg hw]
      rw [this]
      simp
  simp_rw [hK_eq]
  have huncurry_meas : AEMeasurable (Function.uncurry K) (volume.prod volume) := by
    have hKmeas : Measurable (fun p : ℝ × ℝ => K p.1 p.2) := by
      dsimp only [K]
      have hsqrtw : Measurable (fun p : ℝ × ℝ => Real.sqrt p.1) := by fun_prop
      have hgs : Measurable (fun p : ℝ × ℝ =>
          gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (p.2 * Real.sqrt p.1)) :=
        (measurable_gaussianPDFReal (0 : ℝ) (81 : ℝ≥0)).comp
          (measurable_snd.mul hsqrtw)
      have hgw : Measurable (fun p : ℝ × ℝ =>
          gammaPDFReal ((9 : ℝ) / 2) (1 / 18) p.1) :=
        (measurable_gammaPDFReal ((9 : ℝ) / 2) (1 / 18)).comp measurable_fst
      have hreal : Measurable (fun p : ℝ × ℝ =>
          gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (p.2 * Real.sqrt p.1) *
            gammaPDFReal ((9 : ℝ) / 2) (1 / 18) p.1 * Real.sqrt p.1) :=
        (hgs.mul hgw).mul hsqrtw
      refine Measurable.ite (measurableSet_Ioi (a := (0 : ℝ)) |>.preimage measurable_fst) ?_ measurable_const
      refine Measurable.ite (hA.preimage measurable_snd) ?_ measurable_const
      exact hreal.ennreal_ofReal
    exact hKmeas.aemeasurable
  rw [lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := K) huncurry_meas]
  · -- inner w integral for fixed u
    let L : ℝ → ℝ≥0∞ := fun u =>
      if u ∈ A then ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal ((9 : ℝ) / 2) (1 / 18) w * Real.sqrt w *
          gaussianPDFReal (0 : ℝ) (81 : ℝ≥0) (u * Real.sqrt w)) ∂volume else 0
    have hL : ∀ u : ℝ, (∫⁻ w : ℝ, K w u ∂volume) = L u := by
      intro u
      dsimp only [L]
      by_cases hu : u ∈ A
      · rw [if_pos hu]
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1
        funext w
        dsimp only [K]
        by_cases hw : 0 < w
        · rw [if_pos hw, if_pos hu]
          rw [Set.indicator_of_mem (show w ∈ Set.Ioi (0 : ℝ) from hw)]
          congr 1
          ring
        · have hw' : w ∉ Set.Ioi (0 : ℝ) := hw
          rw [if_neg hw, Set.indicator_of_notMem hw']
      · rw [if_neg hu]
        have hzero : ∀ w : ℝ, K w u = 0 := by
          intro w
          dsimp only [K]
          rw [if_neg hu]
          split_ifs <;> simp
        simp [hzero]
    simp_rw [hL]
    have hinner_ld : ∀ u : ℝ, L u =
        (if u ∈ A then ENNReal.ofReal (tDensity14Test u) else 0) := by
      intro u
      dsimp only [L]
      by_cases hu : u ∈ A
      · rw [if_pos hu, if_pos hu]
        exact lintegral_gamma_gauss_eq_ofReal_tDensity u
      · rw [if_neg hu, if_neg hu]
    simp_rw [hinner_ld]
    rw [tMeasure14Test, withDensity_apply _ hA]
    change (∫⁻ y : ℝ, A.indicator
      (fun y => ENNReal.ofReal (tDensity14Test y)) y ∂volume) =
      ∫⁻ y in A, ENNReal.ofReal (tDensity14Test y) ∂volume
    rw [lintegral_indicator hA]

private lemma p14_S_law :
    (Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))).map
      (fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i) = gaussianReal (0 : ℝ) (81 : ℝ≥0) := by
  let μ : Measure (Fin 9 → ℝ) := Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))
  have hbase : MemLp (fun y : ℝ => y) 2 (gaussianReal (0 : ℝ) (9 : ℝ≥0)) := by
    exact memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (9 : ℝ≥0)) (2 : ℝ≥0)
  have hmem_coord : ∀ i : Fin 9, MemLp (fun x : Fin 9 → ℝ => x i) 2 μ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0)) i
    have h := hbase.comp_measurePreserving hmp
    simpa [μ, Function.comp_def] using h
  have hmean_coord : ∀ i : Fin 9, ∫ x : Fin 9 → ℝ, x i ∂μ = 0 := by
    intro i
    have hmap : μ.map (Function.eval i) = gaussianReal (0 : ℝ) (9 : ℝ≥0) := by
      have h := (measurePreserving_eval (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0)) i).map_eq
      simpa [μ] using h
    have hφ : AEMeasurable (Function.eval i) μ := (measurable_pi_apply i).aemeasurable
    have hfm : AEStronglyMeasurable (fun y : ℝ => y) (μ.map (Function.eval i)) := by
      rw [hmap]; exact measurable_id.aestronglyMeasurable
    have h := integral_map hφ hfm
    rw [hmap, integral_id_gaussianReal] at h
    exact h.symm
  have hmean_sum : ∫ x : Fin 9 → ℝ, (∑ i : Fin 9, x i) ∂μ = 0 := by
    rw [integral_finsetSum]
    · simp [hmean_coord]
    · intro i _
      exact (hmem_coord i).integrable (by norm_num : (1 : ENNReal) ≤ (2 : ENNReal))
  have hindep : iIndepFun (fun (i : Fin 9) (x : Fin 9 → ℝ) => x i) μ := by
    have h := iIndepFun_pi (μ := fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))
      (X := fun _ : Fin 9 => (fun y : ℝ => y))
      (fun _ => (measurable_id.aemeasurable : AEMeasurable (fun y : ℝ => y)
        (gaussianReal (0 : ℝ) (9 : ℝ≥0))))
    simpa [μ] using h
  have hcoord_gauss : ∀ i : Fin 9, HasGaussianLaw (fun x : Fin 9 → ℝ => x i) μ := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    have hmap : μ.map (fun x : Fin 9 → ℝ => x i) = gaussianReal (0 : ℝ) (9 : ℝ≥0) := by
      have h := (measurePreserving_eval (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0)) i).map_eq
      simpa [μ] using h
    rw [hmap]
    infer_instance
  have hSgauss : HasGaussianLaw (fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i) μ := by
    let X : Fin 9 → (Fin 9 → ℝ) → ℝ := fun i x => x i
    have h := hindep.hasGaussianLaw_fun_sum hcoord_gauss
    convert h using 1
  have hvar_sum : variance (fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i) μ = 81 := by
    let X : Fin 9 → ℝ → ℝ := fun _ y => y
    have hv := variance_sum_pi (μ := fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0)) (X := X)
      (fun _ => memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (9 : ℝ≥0)) (2 : ℝ≥0))
    have hv' : Var[fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i; μ] = 81 := by
      have hleft : (∑ i : Fin 9, fun ω : Fin 9 → ℝ => X i (ω i)) =
          (fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i) := by
        ext x; rfl
      rw [← hleft]
      change Var[∑ i : Fin 9, fun ω : Fin 9 → ℝ => X i (ω i);
        Measure.pi (fun _ : Fin 9 => gaussianReal (0:ℝ) (9:ℝ≥0))] = 81
      rw [hv]
      simp [X]
      norm_num
    exact hv'
  have hmap := hSgauss.map_eq_gaussianReal
  rw [hmap]
  have hmean' : μ[fun x : Fin 9 → ℝ => ∑ i : Fin 9, x i] = 0 := hmean_sum
  rw [hmean', hvar_sum]
  norm_num

theorem p1_4 : p1_4_stmt := by
  let μG : Measure (Fin 9 → ℝ) :=
    Measure.pi (fun _ : Fin 9 => gaussianReal (0 : ℝ) (9 : ℝ≥0))
  let S : (Fin 9 → ℝ) → ℝ := fun x => ∑ i : Fin 9, x i
  let W : (Fin 9 → ℝ) → ℝ := fun x => ∑ i : Fin 9, (x i) ^ 2
  let ratio : ℝ × ℝ → ℝ := fun q => q.1 / Real.sqrt q.2
  have hS_meas : Measurable S := by fun_prop
  have hW_meas : Measurable W := by fun_prop
  have hratio_meas : Measurable ratio := by fun_prop
  have hprod_meas : Measurable (Prod.map S W) := by
    change Measurable (fun p : (Fin 9 → ℝ) × (Fin 9 → ℝ) => (S p.1, W p.2))
    exact (hS_meas.comp measurable_fst).prodMk (hW_meas.comp measurable_snd)
  have hU_eq : U14 = ratio ∘ Prod.map S W := by
    funext p
    unfold U14 X14 Y14 ratio S W
    rfl
  have hS_law : μG.map S = gaussianReal (0 : ℝ) (81 : ℝ≥0) := by
    simpa [μG, S] using p14_S_law
  have hW_law : μG.map W = gammaMeasure ((9 : ℝ) / 2) (1 / 18) := by
    simpa [μG, W] using
      (withDensity_gE_map_normSq_eq_pi.symm.trans map_normSq_eq_gammaMeasure)
  have hsample_eq : sampleMeasure14 = μG.prod μG := by
    unfold sampleMeasure14
    rfl
  have hprodmap : (μG.prod μG).map (Prod.map S W) =
      (μG.map S).prod (μG.map W) :=
    (Measure.map_prod_map μG μG hS_meas hW_meas).symm
  calc
    (sampleMeasure14).map U14
      = (sampleMeasure14).map (ratio ∘ Prod.map S W) := by rw [hU_eq]
    _ = ((sampleMeasure14).map (Prod.map S W)).map ratio := by
        exact (Measure.map_map hratio_meas hprod_meas).symm
    _ = (((μG.prod μG).map (Prod.map S W)).map ratio) := by
        rw [hsample_eq]
    _ = (((μG.map S).prod (μG.map W)).map ratio) := by
        rw [hprodmap]
    _ = (((gaussianReal (0 : ℝ) (81 : ℝ≥0)).prod
            (gammaMeasure ((9 : ℝ) / 2) (1 / 18))).map ratio) := by
        rw [hS_law, hW_law]
    _ = tMeasure14Test := map_ratio_product_eq_tMeasure
    _ = studentTMeasure14 := by
        unfold tMeasure14Test studentTMeasure14
        congr 1

end

end awesome_exams.ma212.final.y2020_spring.p1_4
