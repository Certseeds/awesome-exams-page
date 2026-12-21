module

public import awesome_exams.ma127.final.y2019_spring.p2_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p2_2

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private def A22 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < Real.pi / 2 ∧ 0 < q.2 ∧ q.2 < Real.cos q.1}

private def B22 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧
    p.2 < Real.sqrt (p.1 - p.1 ^ 2)}

private noncomputable def Phi22 : ℝ × ℝ → ℝ × ℝ := fun q =>
  (q.2 * Real.cos q.1, q.2 * Real.sin q.1)

private noncomputable def DPhi22 (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![ -q.2 * Real.sin q.1, Real.cos q.1;
          q.2 * Real.cos q.1, Real.sin q.1])

private lemma hasFDerivAt_Phi22 (q : ℝ × ℝ) :
    HasFDerivAt Phi22 (DPhi22 q) q := by
  have hθ : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hr : HasFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hcos : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.1)
      (-Real.sin q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hθ.cos
  have hsin : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.1)
      (Real.cos q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hθ.sin
  have h1 := hr.mul hcos
  have h2 := hr.mul hsin
  have hprod := h1.prodMk h2
  have hfun : Phi22 = fun p : ℝ × ℝ => (p.2 * Real.cos p.1, p.2 * Real.sin p.1) := rfl
  rw [hfun]
  refine HasFDerivAt.congr_fderiv hprod ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [DPhi22, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, smul_eq_mul, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact Prod.ext (by ring) (by ring)

private lemma det_DPhi22 (q : ℝ × ℝ) : (DPhi22 q).det = -q.2 := by
  simp [DPhi22, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]
  ring_nf
  have hsc := Real.sin_sq_add_cos_sq q.1
  have hmul : q.2 * Real.sin q.1 ^ 2 + q.2 * Real.cos q.1 ^ 2 = q.2 := by
    rw [← mul_add, hsc, mul_one]
  linarith

private lemma Phi22_continuous : Continuous Phi22 := by
  unfold Phi22
  fun_prop

private lemma Phi22_injOn : Set.InjOn Phi22 A22 := by
  intro q hq q' hq' h
  simp only [A22, Set.mem_ofPred_eq] at hq hq'
  have hx : q.2 * Real.cos q.1 = q'.2 * Real.cos q'.1 := congrArg Prod.fst h
  have hy : q.2 * Real.sin q.1 = q'.2 * Real.sin q'.1 := congrArg Prod.snd h
  have hq2pos : 0 < q.2 := hq.2.2.1
  have hq2'pos : 0 < q'.2 := hq'.2.2.1
  have hsc1 := Real.sin_sq_add_cos_sq q.1
  have hsc2 := Real.sin_sq_add_cos_sq q'.1
  have hsq1 : (q.2 * Real.sin q.1) ^ 2 + (q.2 * Real.cos q.1) ^ 2 = q.2 ^ 2 := by
    calc
      (q.2 * Real.sin q.1) ^ 2 + (q.2 * Real.cos q.1) ^ 2
          = q.2 ^ 2 * (Real.sin q.1 ^ 2 + Real.cos q.1 ^ 2) := by ring
      _ = q.2 ^ 2 := by rw [hsc1, mul_one]
  have hsq2 : (q'.2 * Real.sin q'.1) ^ 2 + (q'.2 * Real.cos q'.1) ^ 2 = q'.2 ^ 2 := by
    calc
      (q'.2 * Real.sin q'.1) ^ 2 + (q'.2 * Real.cos q'.1) ^ 2
          = q'.2 ^ 2 * (Real.sin q'.1 ^ 2 + Real.cos q'.1 ^ 2) := by ring
      _ = q'.2 ^ 2 := by rw [hsc2, mul_one]
  have hsq : q.2 ^ 2 = q'.2 ^ 2 := by
    calc
      q.2 ^ 2 = (q.2 * Real.sin q.1) ^ 2 + (q.2 * Real.cos q.1) ^ 2 := hsq1.symm
      _ = (q'.2 * Real.sin q'.1) ^ 2 + (q'.2 * Real.cos q'.1) ^ 2 := by rw [hx, hy]
      _ = q'.2 ^ 2 := hsq2
  have hr : q.2 = q'.2 := by
    have := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases this with h | h
    · exact h
    · linarith
  have hsin_eq : Real.sin q.1 = Real.sin q'.1 := by
    rw [hr] at hy
    exact mul_left_cancel₀ hq2'pos.ne' hy
  have hq1 : q.1 = q'.1 := by
    refine Real.strictMonoOn_sin.injOn ?_ ?_ hsin_eq
    · exact ⟨by linarith [Real.pi_pos, hq.1], by linarith [hq.2.1]⟩
    · exact ⟨by linarith [Real.pi_pos, hq'.1], by linarith [hq'.2.1]⟩
  exact Prod.ext hq1 hr



private lemma A22_isOpen : IsOpen A22 := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ => q.1)
  have h2 : IsOpen {q : ℝ × ℝ | q.1 < Real.pi / 2} :=
    isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => q.1) continuous_const
  have h3 : IsOpen {q : ℝ × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ => q.2)
  have h4 : IsOpen {q : ℝ × ℝ | q.2 < Real.cos q.1} :=
    isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => q.2)
      (by fun_prop : Continuous fun q : ℝ × ℝ => Real.cos q.1)
  have hA : A22 = {q : ℝ × ℝ | 0 < q.1} ∩ {q | q.1 < Real.pi / 2} ∩
      {q | 0 < q.2} ∩ {q | q.2 < Real.cos q.1} := by
    ext q
    simp [A22, and_assoc]
  rw [hA]
  exact ((h1.inter h2).inter h3).inter h4

private lemma B22_isOpen : IsOpen B22 := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ => p.1)
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < 1} :=
    isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => p.1) continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ => p.2)
  have h4 : IsOpen {p : ℝ × ℝ | p.2 < Real.sqrt (p.1 - p.1 ^ 2)} :=
    isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => p.2)
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sqrt (p.1 - p.1 ^ 2))
  have hB : B22 = {p : ℝ × ℝ | 0 < p.1} ∩ {p | p.1 < 1} ∩
      {p | 0 < p.2} ∩ {p | p.2 < Real.sqrt (p.1 - p.1 ^ 2)} := by
    ext p
    simp [B22, and_assoc]
  rw [hB]
  exact ((h1.inter h2).inter h3).inter h4

private lemma Phi22_maps_A_to_B : A22 ⊆ Phi22 ⁻¹' B22 := by
  intro q hq
  simp only [A22, Set.mem_ofPred_eq] at hq
  rcases hq with ⟨hθ0, hθ2, hr0, hrcos⟩
  have hcos_pos : 0 < Real.cos q.1 := by
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin q.1 :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hx0 : 0 < q.2 * Real.cos q.1 := mul_pos hr0 hcos_pos
  have hy0 : 0 < q.2 * Real.sin q.1 := mul_pos hr0 hsin_pos
  have hcos_le1 : Real.cos q.1 ≤ 1 := Real.cos_le_one q.1
  have hr_lt1 : q.2 < 1 := lt_of_lt_of_le hrcos hcos_le1
  have hx1 : q.2 * Real.cos q.1 < 1 := by
    calc
      q.2 * Real.cos q.1 ≤ q.2 * 1 := mul_le_mul_of_nonneg_left hcos_le1 hr0.le
      _ = q.2 := mul_one q.2
      _ < 1 := hr_lt1
  have hdiff : q.2 * Real.cos q.1 - (q.2 * Real.cos q.1) ^ 2 -
      (q.2 * Real.sin q.1) ^ 2 = q.2 * (Real.cos q.1 - q.2) := by
    have hsc := Real.sin_sq_add_cos_sq q.1
    calc
      q.2 * Real.cos q.1 - (q.2 * Real.cos q.1) ^ 2 -
          (q.2 * Real.sin q.1) ^ 2
          = q.2 * Real.cos q.1 - q.2 ^ 2 *
              (Real.sin q.1 ^ 2 + Real.cos q.1 ^ 2) := by ring
      _ = q.2 * Real.cos q.1 - q.2 ^ 2 := by rw [hsc, mul_one]
      _ = q.2 * (Real.cos q.1 - q.2) := by ring
  have hroot : q.2 * Real.sin q.1 <
      Real.sqrt (q.2 * Real.cos q.1 - (q.2 * Real.cos q.1) ^ 2) := by
    rw [Real.lt_sqrt hy0.le]
    have hpos : 0 < q.2 * (Real.cos q.1 - q.2) :=
      mul_pos hr0 (by linarith)
    linarith [hdiff]
  simp only [Phi22, B22, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨hx0, hx1, hy0, hroot⟩

private lemma Phi22_surj_on_B : B22 ⊆ Phi22 '' A22 := by
  intro p hp
  simp only [B22, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hx0, hx1, hy0, hroot⟩
  have hy2lt : p.2 ^ 2 < p.1 - p.1 ^ 2 := (Real.lt_sqrt hy0.le).mp hroot
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : z ≠ 0 := by
    intro h
    have hre : z.re = 0 := by rw [h]; rfl
    simp [z] at hre
    linarith
  let q : ℝ × ℝ := (Complex.arg z, ‖z‖)
  have harg0 : 0 < Complex.arg z := by
    have hle : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by simp [z, hy0.le])
    have hne : Complex.arg z ≠ 0 := by
      intro h
      have := Complex.arg_eq_zero_iff.mp h
      simp [z] at this
      linarith
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have harg2 : Complex.arg z < Real.pi / 2 := by
    apply Complex.arg_lt_pi_div_two_iff.mpr
    left
    simpa [z] using hx0
  have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_sq : ‖z‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z]
    ring
  have hrcos : ‖z‖ < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz]
    have hnorm_ne : ‖z‖ ≠ 0 := hrpos.ne'
    rw [lt_div_iff₀ hrpos]
    rw [show ‖z‖ * ‖z‖ = ‖z‖ ^ 2 by ring, hnorm_sq]
    have : p.1 ^ 2 + p.2 ^ 2 < p.1 := by linarith
    simpa [z] using this
  have hmemA : q ∈ A22 := by
    simp only [A22, Set.mem_ofPred_eq]
    exact ⟨harg0, harg2, hrpos, hrcos⟩
  refine ⟨q, hmemA, ?_⟩
  simp only [Phi22, q]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  apply Prod.ext
  · simp [z]
  · simp [z]

private lemma Phi22_image : Phi22 '' A22 = B22 := by
  apply Set.Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    exact Phi22_maps_A_to_B hq
  · intro p hp
    exact Phi22_surj_on_B hp



private lemma setIntegral_slice22
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂(μ.prod ν) =
      ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
  calc
    ∫ z in s, f z ∂(μ.prod ν) = ∫ z, s.indicator f z ∂(μ.prod ν) :=
      (MeasureTheory.integral_indicator hs).symm
    _ = ∫ x, ∫ y, s.indicator f (x, y) ∂ν ∂μ :=
      MeasureTheory.integral_prod (s.indicator f)
        ((MeasureTheory.integrable_indicator_iff hs).mpr hf)
    _ = ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      have hslice : MeasurableSet {y : β | (x, y) ∈ s} :=
        hs.preimage (measurable_prodMk_left (x := x))
      have hfun : (fun y : β => s.indicator f (x, y)) =
          {y | (x, y) ∈ s}.indicator (fun y => f (x, y)) := by
        ext y
        by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
      rw [hfun]
      exact MeasureTheory.integral_indicator hslice

private lemma B22_subset_box :
    B22 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  simp only [B22, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hx0, hx1, hy0, hy⟩
  refine ⟨⟨le_of_lt hx0, le_of_lt hx1⟩, ⟨le_of_lt hy0, ?_⟩⟩
  have hrad : p.1 - p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  have hroot : Real.sqrt (p.1 - p.1 ^ 2) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hrad
  linarith

private lemma cartesian_eq_setIntegral (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y)) =
      ∫ p in B22, g p := by
  have hBmeas : MeasurableSet B22 := B22_isOpen.measurableSet
  have hbox : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (volume : Measure (ℝ × ℝ)) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hBint : IntegrableOn g B22 (volume : Measure (ℝ × ℝ)) :=
    hbox.mono_set B22_subset_box
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  have hslice := setIntegral_slice22 (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := B22) hBmeas (f := g) (by simpa only [← hvol] using hBint)
  rw [hvol, hslice]
  symm
  have hpoint : ∀ x : ℝ,
      (∫ y in {y : ℝ | (x, y) ∈ B22}, g (x, y)) =
        (Set.Ioc (0 : ℝ) 1).indicator
          (fun x : ℝ => ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      rcases hx with ⟨hx0, hx1⟩
      by_cases hxlt : x < 1
      · have hslice_eq : {y : ℝ | (x, y) ∈ B22} =
            Set.Ioo 0 (Real.sqrt (x - x ^ 2)) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
          have hmem : (x, y) ∈ B22 ↔
              0 < x ∧ x < 1 ∧ 0 < y ∧ y < Real.sqrt (x - x ^ 2) := by
            simp [B22]
          rw [hmem]
          constructor
          · rintro ⟨_, _, hy0, hy⟩; exact ⟨hy0, hy⟩
          · intro hy; exact ⟨hx0, hxlt, hy.1, hy.2⟩
        have hle : 0 ≤ Real.sqrt (x - x ^ 2) := Real.sqrt_nonneg _
        rw [hslice_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hle]
      · have hxeq : x = 1 := le_antisymm hx1 (le_of_not_gt hxlt)
        subst hxeq
        have hempty : {y : ℝ | ((1 : ℝ), y) ∈ B22} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
          have hmem : ((1 : ℝ), y) ∈ B22 ↔
              0 < (1 : ℝ) ∧ (1 : ℝ) < 1 ∧ 0 < y ∧ y < Real.sqrt (1 - 1 ^ 2) := by
            simp [B22]
          rw [hmem]
          simp
        rw [hempty]
        simp [Real.sqrt_zero]
    · rw [Set.indicator_of_notMem hx]
      have hempty : {y : ℝ | (x, y) ∈ B22} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        have hmem : (x, y) ∈ B22 ↔
            0 < x ∧ x < 1 ∧ 0 < y ∧ y < Real.sqrt (x - x ^ 2) := by
          simp [B22]
        rw [hmem]
        constructor
        · rintro ⟨h0, h1, _, _⟩
          exact absurd ⟨h0, le_of_lt h1⟩ hx
        · intro h; exact False.elim h
      rw [hempty]
      simp
  calc
    (∫ x : ℝ, ∫ y in {y : ℝ | (x, y) ∈ B22}, g (x, y))
        = ∫ x : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
            (fun x : ℝ => ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y)) x := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = ∫ x in Set.Ioc (0 : ℝ) 1,
          ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y) := by
          rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

private lemma A22_subset_box :
    A22 ⊆ Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro q hq
  simp only [A22, Set.mem_ofPred_eq] at hq
  rcases hq with ⟨hθ0, hθ2, hr0, hrcos⟩
  refine ⟨⟨le_of_lt hθ0, le_of_lt hθ2⟩, ⟨le_of_lt hr0, ?_⟩⟩
  have hcos_le : Real.cos q.1 ≤ 1 := Real.cos_le_one q.1
  linarith

private lemma polar_eq_setIntegral (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    polarIntegral2_2 (fun x y => g (x, y)) =
      ∫ q in A22, g (Phi22 q) * q.2 := by
  let H : ℝ × ℝ → ℝ := fun q => g (Phi22 q) * q.2
  have hH : Continuous H := by
    dsimp [H]
    exact (hg.comp Phi22_continuous).mul (by fun_prop : Continuous fun q : ℝ × ℝ => q.2)
  have hAmeas : MeasurableSet A22 := A22_isOpen.measurableSet
  have hbox : IntegrableOn H (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (0 : ℝ) 1)
      (volume : Measure (ℝ × ℝ)) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hAint : IntegrableOn H A22 (volume : Measure (ℝ × ℝ)) :=
    hbox.mono_set A22_subset_box
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  have hslice := setIntegral_slice22 (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := A22) hAmeas (f := H) (by simpa only [← hvol] using hAint)
  rw [hvol, hslice]
  symm
  have hpoint : ∀ θ : ℝ,
      (∫ r in {r : ℝ | (θ, r) ∈ A22}, H (θ, r)) =
        (Set.Ioc (0 : ℝ) (Real.pi / 2)).indicator
          (fun θ : ℝ => ∫ r in (0 : ℝ)..(Real.cos θ), H (θ, r)) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)
    · rw [Set.indicator_of_mem hθ]
      rcases hθ with ⟨hθ0, hθ2⟩
      by_cases hθlt : θ < Real.pi / 2
      · have hslice_eq : {r : ℝ | (θ, r) ∈ A22} =
            Set.Ioo 0 (Real.cos θ) := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
          have hmem : (θ, r) ∈ A22 ↔
              0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r ∧ r < Real.cos θ := by
            simp [A22]
          rw [hmem]
          constructor
          · rintro ⟨_, _, hr0, hr⟩; exact ⟨hr0, hr⟩
          · intro hr; exact ⟨hθ0, hθlt, hr.1, hr.2⟩
        have hle : 0 ≤ Real.cos θ := by
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
          · linarith [Real.pi_pos, hθ0]
          · linarith [hθlt]
        rw [hslice_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hle]
      · have hθeq : θ = Real.pi / 2 := le_antisymm hθ2 (le_of_not_gt hθlt)
        subst hθeq
        have hempty : {r : ℝ | ((Real.pi / 2 : ℝ), r) ∈ A22} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
          have hmem : ((Real.pi / 2 : ℝ), r) ∈ A22 ↔
              0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi / 2 ∧ 0 < r ∧
                r < Real.cos (Real.pi / 2) := by
            simp [A22]
          rw [hmem]
          simp
        rw [hempty]
        simp [Real.cos_pi_div_two]
    · rw [Set.indicator_of_notMem hθ]
      have hempty : {r : ℝ | (θ, r) ∈ A22} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        have hmem : (θ, r) ∈ A22 ↔
            0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r ∧ r < Real.cos θ := by
          simp [A22]
        rw [hmem]
        constructor
        · rintro ⟨h0, h2, _, _⟩
          exact absurd ⟨h0, le_of_lt h2⟩ hθ
        · intro h; exact False.elim h
      rw [hempty]
      simp
  calc
    (∫ θ : ℝ, ∫ r in {r : ℝ | (θ, r) ∈ A22}, H (θ, r))
        = ∫ θ : ℝ, (Set.Ioc (0 : ℝ) (Real.pi / 2)).indicator
            (fun θ : ℝ => ∫ r in (0 : ℝ)..(Real.cos θ), H (θ, r)) θ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with θ
          exact hpoint θ
    _ = ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2),
          ∫ r in (0 : ℝ)..(Real.cos θ), H (θ, r) := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    _ = ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∫ r in (0 : ℝ)..(Real.cos θ), H (θ, r) := by
          rw [← intervalIntegral.integral_of_le
            (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 2))]

private lemma jacobian_A_to_B (g : ℝ × ℝ → ℝ) :
    (∫ p in B22, g p) = ∫ q in A22, g (Phi22 q) * q.2 := by
  have hAmeas : MeasurableSet A22 := A22_isOpen.measurableSet
  have hderiv : ∀ q ∈ A22, HasFDerivWithinAt Phi22 (DPhi22 q) A22 q := by
    intro q _
    exact (hasFDerivAt_Phi22 q).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := A22)
    (f := Phi22) (f' := DPhi22) hAmeas hderiv Phi22_injOn g
  rw [Phi22_image] at hJ
  rw [hJ]
  apply MeasureTheory.setIntegral_congr_fun hAmeas
  intro q hq
  simp only [A22, Set.mem_ofPred_eq] at hq
  have hrpos : 0 < q.2 := hq.2.2.1
  change |(DPhi22 q).det| • g (Phi22 q) = g (Phi22 q) * q.2
  rw [det_DPhi22, abs_neg, abs_of_pos hrpos, smul_eq_mul, mul_comm]

private lemma p2_2_optionD :
    ∀ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) →
      polarIntegral2_2 f = cartesianDIntegral2_2 f := by
  intro f hf
  let g : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  have hg : Continuous g := by
    dsimp [g]
    exact hf
  have hcart : cartesianDIntegral2_2 f =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y) := by
    unfold cartesianDIntegral2_2
    rfl
  have hpol : polarIntegral2_2 f = ∫ q in A22, g (Phi22 q) * q.2 := by
    have := polar_eq_setIntegral g hg
    simpa [g] using this
  calc
    polarIntegral2_2 f = ∫ q in A22, g (Phi22 q) * q.2 := hpol
    _ = ∫ p in B22, g p := (jacobian_A_to_B g).symm
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(Real.sqrt (x - x ^ 2)), g (x, y) :=
        (cartesian_eq_setIntegral g hg).symm
    _ = cartesianDIntegral2_2 f := hcart.symm

private lemma polarIntegral2_2_fst :
    polarIntegral2_2 (fun x _ => x) = Real.pi / 16 := by
  unfold polarIntegral2_2
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..Real.cos θ, r * Real.cos θ * r) = Real.cos θ ^ 4 / 3 := by
    intro θ
    have hcongr :
        (∫ r in (0 : ℝ)..Real.cos θ, r * Real.cos θ * r) =
          ∫ r in (0 : ℝ)..Real.cos θ, Real.cos θ * r ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hrew :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ r in (0 : ℝ)..Real.cos θ, r * Real.cos θ * r) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 4 / 3 := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hrew]
  let F : ℝ → ℝ := fun θ =>
    (Real.sin θ * Real.cos θ ^ 3 / 4 + 3 / 8 * (θ + Real.sin θ * Real.cos θ)) / 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.cos θ ^ 4 / 3) θ := by
    intro θ _
    have hsin : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
    have hcos : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    have hcos3 : HasDerivAt (fun t => Real.cos t ^ 3)
        (3 * Real.cos θ ^ 2 * (-Real.sin θ)) θ := by
      have h := hcos.pow 3
      convert h using 1
    have hterm1 : HasDerivAt (fun t => Real.sin t * Real.cos t ^ 3 / 4)
        ((Real.cos θ * Real.cos θ ^ 3 + Real.sin θ * (3 * Real.cos θ ^ 2 * (-Real.sin θ))) / 4) θ :=
      (hsin.mul hcos3).div_const 4
    have hterm2 : HasDerivAt (fun t => 3 / 8 * (t + Real.sin t * Real.cos t))
        (3 / 8 * (1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)))) θ :=
      ((hasDerivAt_id θ).add (hsin.mul hcos)).const_mul (3 / 8)
    have hF := (hterm1.add hterm2).div_const 3
    convert hF using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), hsc]
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos θ ^ 4 / 3)
      volume (0 : ℝ) (Real.pi / 2) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 4 / 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero]
  ring

private lemma cartesianAIntegral2_2_fst :
    cartesianAIntegral2_2 (fun x _ => x) = 1 / 12 := by
  unfold cartesianAIntegral2_2
  have hinner : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..Real.sqrt (y - y ^ 2), x) = (y - y ^ 2) / 2 := by
    intro y hy
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hy
    have hnonneg : 0 ≤ y - y ^ 2 := by nlinarith [hyI.1, hyI.2]
    rw [integral_id, Real.sq_sqrt hnonneg]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hcongr :
      (∫ y in (0 : ℝ)..1, (y - y ^ 2) / 2) =
        ∫ y in (0 : ℝ)..1, ((1 / 2 : ℝ) * y - (1 / 2 : ℝ) * y ^ 2) := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hcongr, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun y : ℝ => (1 / 2 : ℝ) * y).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ => (1 / 2 : ℝ) * y ^ 2).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

private lemma p2_2_not_optionA :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      polarIntegral2_2 f ≠ cartesianAIntegral2_2 f := by
  refine ⟨fun x _ => x, by fun_prop, ?_⟩
  rw [polarIntegral2_2_fst, cartesianAIntegral2_2_fst]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

private lemma p2_2_not_optionB :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      polarIntegral2_2 f ≠ cartesianBIntegral2_2 f := by
  refine ⟨fun _ _ => (1 : ℝ), continuous_const, ?_⟩
  rw [p2_2_optionD (fun _ _ => (1 : ℝ)) continuous_const]
  unfold cartesianDIntegral2_2 cartesianBIntegral2_2
  have hD : (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..Real.sqrt (x - x ^ 2), (1 : ℝ)) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (x - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp
  have hB : (∫ y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..Real.sqrt (1 - y ^ 2), (1 : ℝ)) =
      ∫ y in (0 : ℝ)..1, Real.sqrt (1 - y ^ 2) := by
    apply intervalIntegral.integral_congr
    intro y _
    simp
  rw [hD, hB]
  apply ne_of_lt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one : (0 : ℝ) < 1)
  · exact (by fun_prop : Continuous fun t : ℝ => Real.sqrt (t - t ^ 2)).continuousOn
  · exact (by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).continuousOn
  · intro t ht
    exact Real.sqrt_le_sqrt (by linarith [ht.2])
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num

private lemma p2_2_not_optionC :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      polarIntegral2_2 f ≠ cartesianCIntegral2_2 f := by
  refine ⟨fun _ _ => (1 : ℝ), continuous_const, ?_⟩
  rw [p2_2_optionD (fun _ _ => (1 : ℝ)) continuous_const]
  unfold cartesianDIntegral2_2 cartesianCIntegral2_2
  have hD : (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..Real.sqrt (x - x ^ 2), (1 : ℝ)) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (x - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp
  have hC : (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, (1 : ℝ)) =
      ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp
  rw [hD, hC]
  apply ne_of_lt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one : (0 : ℝ) < 1)
  · exact (by fun_prop : Continuous fun t : ℝ => Real.sqrt (t - t ^ 2)).continuousOn
  · exact continuousOn_const
  · intro t ht
    have hle : t - t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    calc
      Real.sqrt (t - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num

theorem p2_2 : p2_2_stmt :=
  ⟨p2_2_optionD, p2_2_not_optionA, p2_2_not_optionB, p2_2_not_optionC⟩

end

end awesome_exams.ma127.final.y2019_spring.p2_2
