module

public import awesome_exams.ma127.final.y2023_spring.p1_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p1_5

open MeasureTheory Filter Set
open scoped Topology

public section

private def Fp (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => f p.1 p.2

private def region15 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}

private lemma region15_closed : IsClosed region15 := by
  have h0 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun p : ℝ × ℝ => p.2) continuous_const continuous_snd)
  have h1 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := by
    simpa using (isClosed_le (f := fun p : ℝ × ℝ => p.2)
      (g := fun p : ℝ × ℝ => p.1) continuous_snd continuous_fst)
  have h2 : IsClosed {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1} := by
    simpa using (isClosed_le
      (f := fun p : ℝ × ℝ => (p.1 - 1) ^ 2 + p.2 ^ 2)
      (g := fun _ : ℝ × ℝ => (1 : ℝ)) (by fun_prop) continuous_const)
  have hR : region15 = {p : ℝ × ℝ | 0 ≤ p.2} ∩
      {p : ℝ × ℝ | p.2 ≤ p.1} ∩
        {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1} := by
    ext p
    simp [region15, and_assoc]
  rw [hR]
  exact (h0.inter h1).inter h2

private lemma region15_measurable : MeasurableSet region15 := region15_closed.measurableSet

private lemma region15_subset_box :
    region15 ⊆ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  rcases hp with ⟨hy0, hyx, hcirc⟩
  have hx0 : 0 ≤ p.1 := le_trans hy0 hyx
  have hx2 : (p.1 - 1) ^ 2 ≤ 1 := by nlinarith [hcirc, sq_nonneg p.2]
  have hxabs : |p.1 - 1| ≤ 1 := (sq_le_one_iff_abs_le_one (p.1 - 1)).mp hx2
  have hxle := abs_le.mp hxabs
  have hy2 : p.2 ^ 2 ≤ 1 := by nlinarith [hcirc, sq_nonneg (p.1 - 1)]
  have hyabs : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one p.2).mp hy2
  have hyle := abs_le.mp hyabs
  exact ⟨⟨hx0, by linarith [hxle.2]⟩, ⟨hy0, by linarith [hyle.2]⟩⟩

private lemma region15_compact : IsCompact region15 := by
  have hbox : IsCompact
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  exact IsCompact.of_isClosed_subset hbox region15_closed region15_subset_box

private lemma region15_indicator_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    Integrable (region15.indicator (Fp f)) (volume : Measure (ℝ × ℝ)) := by
  have hcont : Continuous (Fp f) := hf
  have hFint : IntegrableOn (Fp f) region15 (volume : Measure (ℝ × ℝ)) :=
    hcont.continuousOn.integrableOn_compact region15_compact
  exact (integrable_indicator_iff region15_measurable).mpr hFint

private lemma region15_integral_eq_iterated {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    (∫ p in region15, Fp f p) =
      ∫ x : ℝ, ∫ y : ℝ, region15.indicator (Fp f) (x, y) := by
  have hInd : Integrable (region15.indicator (Fp f))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h := region15_indicator_integrable hf
    rwa [Measure.volume_eq_prod ℝ ℝ] at h
  rw [← integral_indicator region15_measurable]
  rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
  exact MeasureTheory.integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := region15.indicator (Fp f)) hInd

private lemma region15_inner_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    Integrable (fun x : ℝ => ∫ y : ℝ, region15.indicator (Fp f) (x, y))
      (volume : Measure ℝ) := by
  have h := region15_indicator_integrable hf
  rw [Measure.volume_eq_prod ℝ ℝ] at h
  exact h.integral_prod_left

private lemma slice_low {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    {y : ℝ | (x, y) ∈ region15} = Set.Icc (0 : ℝ) x := by
  ext y
  simp only [region15, mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hy0, hyx, _⟩
    exact ⟨hy0, hyx⟩
  · intro ⟨hy0, hyx⟩
    have hy2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
    have hxprod : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
    have hx2 : x ^ 2 ≤ 2 * x - x ^ 2 := by nlinarith
    have hcirc : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by nlinarith
    exact ⟨hy0, hyx, hcirc⟩

private lemma slice_high {x : ℝ} (hx0 : 1 ≤ x) (hx1 : x ≤ 2) :
    {y : ℝ | (x, y) ∈ region15} =
      Set.Icc (0 : ℝ) (Real.sqrt (2 * x - x ^ 2)) := by
  ext y
  have hrad : 0 ≤ 2 * x - x ^ 2 := by
    have hfac : 2 * x - x ^ 2 = x * (2 - x) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  let h : ℝ := Real.sqrt (2 * x - x ^ 2)
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : h ^ 2 = 2 * x - x ^ 2 := Real.sq_sqrt hrad
  have hh_le_x : h ≤ x := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · have hxprod : 0 ≤ x * (x - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  dsimp only [h] at hh0 hh2 hh_le_x
  simp only [region15, mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hy0, _, hcirc⟩
    refine ⟨hy0, ?_⟩
    have hy2 : y ^ 2 ≤ h ^ 2 := by
      rw [hh2]
      nlinarith [hcirc]
    exact (Real.le_sqrt hy0 hrad).mpr (by rwa [← hh2])
  · intro ⟨hy0, hyh⟩
    have hy2 : y ^ 2 ≤ 2 * x - x ^ 2 := (Real.le_sqrt hy0 hrad).mp hyh
    have hyx : y ≤ x := le_trans hyh hh_le_x
    have hcirc : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by nlinarith [hy2]
    exact ⟨hy0, hyx, hcirc⟩

private lemma inner_region_low {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y : ℝ, region15.indicator (Fp f) (x, y)) =
      ∫ y in (0 : ℝ)..x, f x y := by
  have hslice_meas : MeasurableSet {y : ℝ | (x, y) ∈ region15} :=
    region15_measurable.preimage (measurable_prodMk_left (x := x))
  have hfun : (fun y : ℝ => region15.indicator (Fp f) (x, y)) =
      {y : ℝ | (x, y) ∈ region15}.indicator (fun y : ℝ => f x y) := by
    funext y
    by_cases h : (x, y) ∈ region15
    · have hy : y ∈ {y : ℝ | (x, y) ∈ region15} := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hy]
      simp [Fp]
    · have hy : y ∉ {y : ℝ | (x, y) ∈ region15} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hy]
  rw [hfun, integral_indicator hslice_meas, slice_low hx0 hx1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx0]

private lemma inner_region_high {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hx0 : 1 ≤ x) (hx1 : x ≤ 2) :
    (∫ y : ℝ, region15.indicator (Fp f) (x, y)) =
      ∫ y in (0 : ℝ)..(Real.sqrt (2 * x - x ^ 2)), f x y := by
  have hslice_meas : MeasurableSet {y : ℝ | (x, y) ∈ region15} :=
    region15_measurable.preimage (measurable_prodMk_left (x := x))
  have hfun : (fun y : ℝ => region15.indicator (Fp f) (x, y)) =
      {y : ℝ | (x, y) ∈ region15}.indicator (fun y : ℝ => f x y) := by
    funext y
    by_cases h : (x, y) ∈ region15
    · have hy : y ∈ {y : ℝ | (x, y) ∈ region15} := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hy]
      simp [Fp]
    · have hy : y ∉ {y : ℝ | (x, y) ∈ region15} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hy]
  rw [hfun, integral_indicator hslice_meas, slice_high hx0 hx1]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg (2 * x - x ^ 2))]

private lemma optionD_eq_region {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    optionD15 f = ∫ p in region15, Fp f p := by
  let G : ℝ → ℝ := fun x : ℝ =>
    ∫ y : ℝ, region15.indicator (Fp f) (x, y)
  have hGint : Integrable G (volume : Measure ℝ) := by
    simpa [G] using region15_inner_integrable hf
  have hregion_eq : (∫ p in region15, Fp f p) = ∫ x : ℝ, G x := by
    simpa [G] using region15_integral_eq_iterated hf
  have hG_zero : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 2 → G x = 0 := by
    intro x hx
    have hslice_empty : {y : ℝ | (x, y) ∈ region15} = ∅ := by
      ext y
      simp only [region15, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have hx0 : 0 ≤ x := le_trans h.1 h.2.1
      have hx2 : (x - 1) ^ 2 ≤ 1 := by
        nlinarith [h.2.2, sq_nonneg y]
      have hxabs : |x - 1| ≤ 1 := (sq_le_one_iff_abs_le_one (x - 1)).mp hx2
      have hxle := abs_le.mp hxabs
      exact hx ⟨hx0, by linarith [hxle.2]⟩
    have hfun : (fun y : ℝ => region15.indicator (Fp f) (x, y)) = 0 := by
      funext y
      have hmem : (x, y) ∉ region15 := by
        intro h
        have hy : y ∈ {y : ℝ | (x, y) ∈ region15} := h
        rw [hslice_empty] at hy
        exact hy
      rw [Set.indicator_of_notMem hmem]
      rfl
    dsimp [G]
    rw [hfun]
    simp
  have hcollapse : (∫ x : ℝ, G x) = ∫ x in Set.Icc (0 : ℝ) 2, G x := by
    have hfun : G = (Set.Icc (0 : ℝ) 2).indicator G := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hG_zero x hx]
    calc
      (∫ x : ℝ, G x) = ∫ x : ℝ, (Set.Icc (0 : ℝ) 2).indicator G x := by
        conv_lhs => rw [hfun]
      _ = ∫ x in Set.Icc (0 : ℝ) 2, G x := integral_indicator measurableSet_Icc
  have hpart : (∫ x in Set.Icc (0 : ℝ) 2, G x) =
      (∫ x in Set.Icc (0 : ℝ) 1, G x) + ∫ x in Set.Ioc (1 : ℝ) 2, G x := by
    have hUnion : Set.Icc (0 : ℝ) 2 =
        Set.Icc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases hx1 : x ≤ 1
        · exact Or.inl ⟨hx.1, hx1⟩
        · exact Or.inr ⟨lt_of_not_ge hx1, hx.2⟩
      · rintro (h | h)
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
    have hdisj : Disjoint (Set.Icc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) 2) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    rw [hUnion]
    exact setIntegral_union hdisj measurableSet_Ioc hGint.integrableOn hGint.integrableOn
  have hsplit_eq :
      (∫ x in Set.Icc (0 : ℝ) 1, G x) + ∫ x in Set.Ioc (1 : ℝ) 2, G x =
        (∫ x in (0 : ℝ)..1, G x) + ∫ x in (1 : ℝ)..2, G x := by
    congr 1
    · rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    · rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hcongr1 : Set.EqOn G (fun x : ℝ => ∫ y in (0 : ℝ)..x, f x y)
      (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    exact inner_region_low hx'.1 hx'.2
  have hcongr2 : Set.EqOn G
      (fun x : ℝ => ∫ y in (0 : ℝ)..(Real.sqrt (2 * x - x ^ 2)), f x y)
      (Set.uIcc (1 : ℝ) 2) := by
    intro x hx
    have hx' : 1 ≤ x ∧ x ≤ 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hx
    exact inner_region_high hx'.1 hx'.2
  have heq1 : (∫ x in (0 : ℝ)..1, G x) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, f x y :=
    intervalIntegral.integral_congr hcongr1
  have heq2 : (∫ x in (1 : ℝ)..2, G x) =
      ∫ x in (1 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt (2 * x - x ^ 2)), f x y :=
    intervalIntegral.integral_congr hcongr2
  unfold optionD15
  rw [hregion_eq, hcollapse, hpart, hsplit_eq, heq1, heq2]

private def S15 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ Real.pi / 4 ∧ 0 < q.1 ∧
    q.1 ≤ 2 * Real.cos q.2}

private lemma S15_measurable : MeasurableSet S15 := by
  have h1 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ Real.pi / 4} :=
    measurableSet_le measurable_snd measurable_const
  have h3 : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h4 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 2 * Real.cos q.2} :=
    measurableSet_le measurable_fst
      (measurable_const.mul (Real.continuous_cos.measurable.comp measurable_snd))
  have hR : S15 = {q : ℝ × ℝ | 0 ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ Real.pi / 4} ∩
      {q : ℝ × ℝ | 0 < q.1} ∩ {q : ℝ × ℝ | q.1 ≤ 2 * Real.cos q.2} := by
    ext q
    simp only [S15, mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [hR]
  exact ((h1.inter h2).inter h3).inter h4

private lemma sin_nonneg_and_le_cos_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (0 ≤ Real.sin θ ∧ Real.sin θ ≤ Real.cos θ) ↔
      θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := by
  constructor
  · intro h
    have hsin0 := h.1
    have hle := h.2
    have hθ0 : 0 ≤ θ := by
      by_contra hneg
      have hlt : θ < 0 := lt_of_not_ge hneg
      have hsneg : Real.sin θ < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ.1
      linarith
    refine ⟨hθ0, ?_⟩
    by_contra hleθ
    have hgt : Real.pi / 4 < θ := lt_of_not_ge hleθ
    by_cases hhalf : θ ≤ Real.pi / 2
    · have hxge : -(Real.pi / 2) ≤ Real.pi / 2 - θ := by linarith
      have hxy : Real.pi / 2 - θ < θ := by linarith
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two hxge hhalf hxy
      rw [Real.sin_pi_div_two_sub] at hlt
      linarith
    · have hhalfle : Real.pi / 2 ≤ θ := le_of_not_ge hhalf
      have hcosnonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hhalfle (by linarith [hθ.2])
      have hsinpos : 0 < Real.sin θ := by
        have hpos : 0 < θ := by linarith [Real.pi_pos]
        exact Real.sin_pos_of_pos_of_lt_pi hpos hθ.2
      linarith
  · intro h
    have hθ0 : 0 ≤ θ := h.1
    have hθle : θ ≤ Real.pi / 4 := h.2
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hθle, Real.pi_pos])
    refine ⟨hsin0, ?_⟩
    have hxle : θ ≤ Real.pi / 2 - θ := by linarith
    have hybounds : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith
    have hxlower : -(Real.pi / 2) ≤ θ := by linarith
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two hxlower hybounds hxle
    rwa [Real.sin_pi_div_two_sub] at hle

private lemma polarCoord_mem_region15_iff {q : ℝ × ℝ}
    (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ region15 ↔ q ∈ S15 := by
  have hq1 : 0 < q.1 := hq.1
  have hqθ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
  have hcirc_iff : (q.1 * Real.cos q.2 - 1) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 1 ↔
      q.1 ≤ 2 * Real.cos q.2 := by
    have hexp : (q.1 * Real.cos q.2 - 1) ^ 2 + (q.1 * Real.sin q.2) ^ 2 =
        q.1 ^ 2 - 2 * q.1 * Real.cos q.2 + 1 := by
      calc
        (q.1 * Real.cos q.2 - 1) ^ 2 + (q.1 * Real.sin q.2) ^ 2
            = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) -
                2 * q.1 * Real.cos q.2 + 1 := by ring
        _ = q.1 ^ 2 - 2 * q.1 * Real.cos q.2 + 1 := by
              rw [Real.cos_sq_add_sin_sq q.2, mul_one]
    constructor
    · intro h
      rw [hexp] at h
      have hq1le' : q.1 * q.1 ≤ q.1 * (2 * Real.cos q.2) := by
        nlinarith
      exact (mul_le_mul_iff_of_pos_left hq1).mp hq1le'
    · intro h
      rw [hexp]
      have hmul : q.1 * q.1 ≤ q.1 * (2 * Real.cos q.2) :=
        (mul_le_mul_iff_of_pos_left hq1).mpr h
      nlinarith
  rw [polarCoord_symm_apply]
  simp only [region15, S15, mem_ofPred_eq]
  have hsin0_iff : 0 ≤ q.1 * Real.sin q.2 ↔ 0 ≤ Real.sin q.2 :=
    mul_nonneg_iff_of_pos_left hq1
  have hsinle_iff : q.1 * Real.sin q.2 ≤ q.1 * Real.cos q.2 ↔
      Real.sin q.2 ≤ Real.cos q.2 :=
    mul_le_mul_iff_of_pos_left hq1
  have hθ_iff := sin_nonneg_and_le_cos_iff hqθ
  constructor
  · rintro ⟨h0, hle, hcirc⟩
    have hsin0 := hsin0_iff.mp h0
    have hsinle := hsinle_iff.mp hle
    have hθ := hθ_iff.mp ⟨hsin0, hsinle⟩
    have hqle := hcirc_iff.mp hcirc
    exact ⟨hθ.1, hθ.2, hq1, hqle⟩
  · rintro ⟨hθ0, hθle, _, hqle⟩
    have hθ := hθ_iff.mpr ⟨hθ0, hθle⟩
    exact ⟨hsin0_iff.mpr hθ.1, hsinle_iff.mpr hθ.2, hcirc_iff.mpr hqle⟩

private lemma S15_indicator_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    Integrable (S15.indicator (fun q : ℝ × ℝ => q.1 • Fp f (polarCoord.symm q)))
      (volume : Measure (ℝ × ℝ)) := by
  let baseS : ℝ × ℝ → ℝ := fun q => q.1 • Fp f (polarCoord.symm q)
  have hbase_cont : Continuous baseS := by
    dsimp [baseS]
    have hF : Continuous (Fp f) := hf
    have hsymm : Continuous (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) :=
      continuous_polarCoord_symm
    exact continuous_fst.smul (hF.comp hsymm)
  let boxS : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 4)
  have hbox_compact : IsCompact boxS :=
    isCompact_Icc.prod isCompact_Icc
  have hS_sub_box : S15 ⊆ boxS := by
    intro q hq
    rcases hq with ⟨hqθ0, hqθle, hq1pos, hq1le⟩
    have hcos_le : Real.cos q.2 ≤ 1 := Real.cos_le_one q.2
    exact ⟨⟨le_of_lt hq1pos, by linarith [hq1le, hcos_le]⟩,
      ⟨hqθ0, hqθle⟩⟩
  have hbound := hbox_compact.exists_bound_of_continuousOn hbase_cont.continuousOn
  obtain ⟨M, hM⟩ := hbound
  let M0 : ℝ := max M 0
  have hS_lt_top : (volume : Measure (ℝ × ℝ)) S15 < ⊤ := by
    have hle : (volume : Measure (ℝ × ℝ)) S15 ≤
        (volume : Measure (ℝ × ℝ)) boxS := measure_mono hS_sub_box
    exact hle.trans_lt hbox_compact.measure_lt_top
  have hfC : ∀ᵐ q ∂((volume : Measure (ℝ × ℝ)).restrict S15), ‖baseS q‖ ≤ M0 := by
    have hmem : ∀ᵐ q ∂((volume : Measure (ℝ × ℝ)).restrict S15), q ∈ S15 :=
      ae_restrict_mem S15_measurable
    filter_upwards [hmem] with q hq
    have hqbound := hM q (hS_sub_box hq)
    exact hqbound.trans (le_max_left M 0)
  have hIntOn : IntegrableOn baseS S15 (volume : Measure (ℝ × ℝ)) :=
    IntegrableOn.of_bound hS_lt_top hbase_cont.measurable.aestronglyMeasurable M0 hfC
  simpa [baseS] using (integrable_indicator_iff S15_measurable).mpr hIntOn

private lemma polarCoord_eq_region {f : ℝ → ℝ → ℝ} (hf : Continuous2_15 f) :
    polarIntegral15 f = ∫ p in region15, Fp f p := by
  let baseS : ℝ × ℝ → ℝ := fun q => q.1 • Fp f (polarCoord.symm q)
  have hbase_int := S15_indicator_integrable hf
  have hpolar_region : (∫ p in region15, Fp f p) =
      ∫ q in polarCoord.target,
        q.1 • region15.indicator (Fp f) (polarCoord.symm q) := by
    rw [← integral_indicator region15_measurable]
    exact (integral_comp_polarCoord_symm (region15.indicator (Fp f))).symm
  have htarget_eq : (∫ q in polarCoord.target,
        q.1 • region15.indicator (Fp f) (polarCoord.symm q)) =
      ∫ q in polarCoord.target, S15.indicator baseS q := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro q hq
    dsimp only
    by_cases hmem : q ∈ S15
    · have hregionmem : polarCoord.symm q ∈ region15 :=
        (polarCoord_mem_region15_iff hq).mpr hmem
      rw [Set.indicator_of_mem hregionmem, Set.indicator_of_mem hmem]
    · have hregionnot : polarCoord.symm q ∉ region15 :=
        fun h => hmem ((polarCoord_mem_region15_iff hq).mp h)
      rw [Set.indicator_of_notMem hregionnot, Set.indicator_of_notMem hmem]
      simp
  have hsubsetTarget : S15 ⊆ polarCoord.target := by
    intro q hq
    rcases hq with ⟨hqθ0, hqθle, hq1pos, _⟩
    refine ⟨hq1pos, ?_, ?_⟩
    · linarith [hqθ0, Real.pi_pos]
    · linarith [hqθle, Real.pi_pos]
  have hS_eq : (∫ q in polarCoord.target, S15.indicator baseS q) =
      ∫ q in S15, baseS q := by
    calc
      (∫ q in polarCoord.target, S15.indicator baseS q)
          = ∫ q in polarCoord.target ∩ S15, baseS q :=
            MeasureTheory.setIntegral_indicator S15_measurable
      _ = ∫ q in S15, baseS q := by
            rw [Set.inter_eq_right.mpr hsubsetTarget]
  have hswap : (∫ q : ℝ × ℝ, S15.indicator baseS q) =
      ∫ z : ℝ × ℝ, (S15.indicator baseS) z.swap := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
    exact (MeasureTheory.integral_prod_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (S15.indicator baseS)).symm
  have hIndProd : Integrable (S15.indicator baseS)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [Measure.volume_eq_prod ℝ ℝ] at hbase_int
  have hswapInt : Integrable (fun z : ℝ × ℝ => (S15.indicator baseS) z.swap)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [Function.comp_def] using hIndProd.swap
  have hFubini : (∫ z : ℝ × ℝ, (S15.indicator baseS) z.swap) =
      ∫ θ : ℝ, ∫ r : ℝ, (S15.indicator baseS) (r, θ) := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))
      (f := fun z : ℝ × ℝ => (S15.indicator baseS) z.swap) hswapInt
  have hH_eq : ∀ θ : ℝ,
      (∫ r : ℝ, (S15.indicator baseS) (r, θ)) =
        (Set.Icc (0 : ℝ) (Real.pi / 4)).indicator
          (fun θ : ℝ => ∫ r in (0 : ℝ)..(2 * Real.cos θ), baseS (r, θ)) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4)
    · rw [Set.indicator_of_mem hθ]
      have hfun : (fun r : ℝ => (S15.indicator baseS) (r, θ)) =
          (Set.Ioc (0 : ℝ) (2 * Real.cos θ)).indicator
            (fun r : ℝ => baseS (r, θ)) := by
        funext r
        by_cases hr : r ∈ Set.Ioc (0 : ℝ) (2 * Real.cos θ)
        · have hmem : (r, θ) ∈ S15 :=
            ⟨hθ.1, hθ.2, hr.1, hr.2⟩
          have hr' : r ∈ Set.Ioc (0 : ℝ) (2 * Real.cos θ) := hr
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr']
        · have hnot : (r, θ) ∉ S15 := by
            intro hmem
            exact hr ⟨hmem.2.2.1, hmem.2.2.2⟩
          have hr' : r ∉ Set.Ioc (0 : ℝ) (2 * Real.cos θ) := hr
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr']
      rw [hfun, integral_indicator measurableSet_Ioc]
      have hcos_nonneg : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * Real.cos θ)]
    · rw [Set.indicator_of_notMem hθ]
      have hzero : (fun r : ℝ => (S15.indicator baseS) (r, θ)) = 0 := by
        funext r
        have hnot : (r, θ) ∉ S15 := by
          intro hmem
          exact hθ ⟨hmem.1, hmem.2.1⟩
        rw [Set.indicator_of_notMem hnot]
        rfl
      rw [hzero]
      simp
  have hpolar_eval : (∫ θ : ℝ, ∫ r : ℝ, (S15.indicator baseS) (r, θ)) =
      polarIntegral15 f := by
    have h1 : (∫ θ : ℝ, ∫ r : ℝ, (S15.indicator baseS) (r, θ)) =
        ∫ θ : ℝ, (Set.Icc (0 : ℝ) (Real.pi / 4)).indicator
          (fun θ : ℝ => ∫ r in (0 : ℝ)..(2 * Real.cos θ), baseS (r, θ)) θ := by
      apply integral_congr_ae
      exact Eventually.of_forall hH_eq
    rw [h1, integral_indicator measurableSet_Icc]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
    unfold polarIntegral15
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro r _
    dsimp [baseS]
    rw [polarCoord_symm_apply]
    simp [Fp]
    ring
  have hcalc : (∫ p in region15, Fp f p) = polarIntegral15 f :=
    calc
      (∫ p in region15, Fp f p)
          = ∫ q in polarCoord.target,
              q.1 • region15.indicator (Fp f) (polarCoord.symm q) := hpolar_region
      _ = ∫ q in polarCoord.target, S15.indicator baseS q := htarget_eq
      _ = ∫ q in S15, baseS q := hS_eq
      _ = ∫ q : ℝ × ℝ, S15.indicator baseS q :=
            (integral_indicator S15_measurable).symm
      _ = ∫ z : ℝ × ℝ, (S15.indicator baseS) z.swap := hswap
      _ = ∫ θ : ℝ, ∫ r : ℝ, (S15.indicator baseS) (r, θ) := hFubini
      _ = polarIntegral15 f := hpolar_eval
  exact hcalc.symm

private lemma sqrt_one_sub_sq_zero_one :
    (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 4 := by
  let f : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2)
  have htotal : (∫ x in (-1 : ℝ)..1, f x) = Real.pi / 2 := by
    simpa [f] using integral_sqrt_one_sub_sq
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hInt1 : IntervalIntegrable f volume (-1 : ℝ) 0 := hcont.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable f volume (0 : ℝ) 1 := hcont.intervalIntegrable _ _
  have hsplit : (∫ x in (-1 : ℝ)..1, f x) =
      (∫ x in (-1 : ℝ)..0, f x) + ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have heq : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    have hneg := intervalIntegral.integral_comp_neg (f := f)
      (a := (0 : ℝ)) (b := 1)
    have hfun : (fun x : ℝ => f (-x)) = f := by
      funext x
      dsimp [f]
      rw [neg_sq]
    rw [hfun] at hneg
    simpa using hneg.symm
  rw [hsplit, heq] at htotal
  linarith

private lemma integral_sqrt_two_mul_sub_sq_zero_one :
    (∫ y in (0 : ℝ)..1, Real.sqrt (2 * y - y ^ 2)) = Real.pi / 4 := by
  have hsqrteq : (fun y : ℝ => Real.sqrt (2 * y - y ^ 2)) =
      fun y : ℝ => Real.sqrt (1 - (1 - y) ^ 2) := by
    funext y
    congr 1
    ring
  rw [hsqrteq]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => Real.sqrt (1 - u ^ 2)) (a := (0 : ℝ)) (b := 1) (d := 1)
  have hcomp : (∫ y in (0 : ℝ)..1, Real.sqrt (1 - (1 - y) ^ 2)) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
    simpa using hsub
  rw [hcomp]
  exact sqrt_one_sub_sq_zero_one

private lemma optionA_const_one :
    optionA15 (fun _ _ => (1 : ℝ)) = Real.pi / 4 - 1 / 2 := by
  unfold optionA15
  have hinner : ∀ y : ℝ,
      (∫ x in y..(Real.sqrt (2 * y - y ^ 2)),
        (fun _ _ => (1 : ℝ)) x y) = Real.sqrt (2 * y - y ^ 2) - y := by
    intro y
    rw [intervalIntegral.integral_const]
    simp
  have hcongr : (∫ y in (0 : ℝ)..1,
        ∫ x in y..(Real.sqrt (2 * y - y ^ 2)),
          (fun _ _ => (1 : ℝ)) x y) =
      ∫ y in (0 : ℝ)..1, (Real.sqrt (2 * y - y ^ 2) - y) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hinner y
  rw [hcongr]
  have hsplit : (∫ y in (0 : ℝ)..1, (Real.sqrt (2 * y - y ^ 2) - y)) =
      (∫ y in (0 : ℝ)..1, Real.sqrt (2 * y - y ^ 2)) - ∫ y in (0 : ℝ)..1, y := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ => Real.sqrt (2 * y - y ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => y).intervalIntegrable _ _)]
  rw [hsplit, integral_sqrt_two_mul_sub_sq_zero_one, integral_id]
  norm_num

private lemma sqrt_one_sub_sq_sq_zero_one :
    (∫ y in (0 : ℝ)..1, Real.sqrt (1 - y ^ 2)) = Real.pi / 4 :=
  sqrt_one_sub_sq_zero_one

private lemma optionB_const_one :
    optionB15 (fun _ _ => (1 : ℝ)) = Real.pi / 4 - 1 / 2 := by
  unfold optionB15
  have hinner : ∀ y : ℝ,
      (∫ x in (1 - Real.sqrt (1 - y ^ 2))..y,
        (fun _ _ => (1 : ℝ)) x y) =
        y - 1 + Real.sqrt (1 - y ^ 2) := by
    intro y
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hcongr : (∫ y in (0 : ℝ)..1,
        ∫ x in (1 - Real.sqrt (1 - y ^ 2))..y,
          (fun _ _ => (1 : ℝ)) x y) =
      ∫ y in (0 : ℝ)..1, (y - 1 + Real.sqrt (1 - y ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hinner y
  rw [hcongr]
  have hsplit : (∫ y in (0 : ℝ)..1, (y - 1 + Real.sqrt (1 - y ^ 2))) =
      (∫ y in (0 : ℝ)..1, (y - 1)) + ∫ y in (0 : ℝ)..1, Real.sqrt (1 - y ^ 2) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ => y - 1).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => Real.sqrt (1 - y ^ 2)).intervalIntegrable _ _)]
  have hlin : (∫ y in (0 : ℝ)..1, (y - 1)) = -1 / 2 := by
    have hsub : (∫ y in (0 : ℝ)..1, (y - 1)) =
        (∫ y in (0 : ℝ)..1, y) - ∫ y in (0 : ℝ)..1, (1 : ℝ) := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ => y).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
    rw [hsub, integral_id, intervalIntegral.integral_const]
    simp
    norm_num
  rw [hsplit, hlin, sqrt_one_sub_sq_sq_zero_one]
  ring

private lemma integral_sqrt_two_mul_sub_sq_one_two :
    (∫ x in (1 : ℝ)..2, Real.sqrt (2 * x - x ^ 2)) = Real.pi / 4 := by
  have hsqrteq : (fun x : ℝ => Real.sqrt (2 * x - x ^ 2)) =
      fun x : ℝ => Real.sqrt (1 - (x - 1) ^ 2) := by
    funext x
    congr 1
    ring
  rw [hsqrteq]
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun u : ℝ => Real.sqrt (1 - u ^ 2)) (a := (1 : ℝ)) (b := 2) (d := -1)
  have hcomp : (∫ x in (1 : ℝ)..2, Real.sqrt (1 - (x - 1) ^ 2)) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
    have h2 : (2 : ℝ) + -1 = 1 := by norm_num
    rw [h2] at hshift
    simpa [sub_eq_add_neg] using hshift
  rw [hcomp]
  exact sqrt_one_sub_sq_zero_one

private lemma optionC_const_one :
    optionC15 (fun _ _ => (1 : ℝ)) = 1 + Real.pi / 2 := by
  unfold optionC15
  have hinner1 : ∀ x : ℝ,
      (∫ y in (-x)..x, (fun _ _ => (1 : ℝ)) x y) = 2 * x := by
    intro x
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hinner2 : ∀ x : ℝ,
      (∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)),
        (fun _ _ => (1 : ℝ)) x y) = 2 * Real.sqrt (2 * x - x ^ 2) := by
    intro x
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hcongr1 : (∫ x in (0 : ℝ)..1,
        ∫ y in (-x)..x, (fun _ _ => (1 : ℝ)) x y) =
      ∫ x in (0 : ℝ)..1, 2 * x := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hinner1 x
  have hcongr2 : (∫ x in (1 : ℝ)..2,
        ∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)),
          (fun _ _ => (1 : ℝ)) x y) =
      ∫ x in (1 : ℝ)..2, 2 * Real.sqrt (2 * x - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hinner2 x
  rw [hcongr1, hcongr2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sqrt_two_mul_sub_sq_one_two]
  rw [integral_id]
  ring

private lemma polar_const_one :
    polarIntegral15 (fun _ _ => (1 : ℝ)) = Real.pi / 4 + 1 / 2 := by
  unfold polarIntegral15
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..(2 * Real.cos θ),
        (fun _ _ => (1 : ℝ)) (r * Real.cos θ) (r * Real.sin θ) * r) =
        2 * Real.cos θ ^ 2 := by
    intro θ
    simp only [one_mul]
    rw [integral_id]
    ring
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 4),
        ∫ r in (0 : ℝ)..(2 * Real.cos θ),
          (fun _ _ => (1 : ℝ)) (r * Real.cos θ) (r * Real.sin θ) * r) =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), 2 * Real.cos θ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  rw [hsq]
  ring

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [polarCoord_eq_region hf, optionD_eq_region hf]
  · intro h
    have hc : Continuous2_15 (fun _ _ => (1 : ℝ)) := by
      unfold Continuous2_15
      exact continuous_const
    have h1 := h (fun _ _ => (1 : ℝ)) hc
    rw [polar_const_one, optionA_const_one] at h1
    linarith
  · intro h
    have hc : Continuous2_15 (fun _ _ => (1 : ℝ)) := by
      unfold Continuous2_15
      exact continuous_const
    have h1 := h (fun _ _ => (1 : ℝ)) hc
    rw [polar_const_one, optionB_const_one] at h1
    linarith
  · intro h
    have hc : Continuous2_15 (fun _ _ => (1 : ℝ)) := by
      unfold Continuous2_15
      exact continuous_const
    have h1 := h (fun _ _ => (1 : ℝ)) hc
    rw [polar_const_one, optionC_const_one] at h1
    linarith [Real.pi_pos]

end
end awesome_exams.ma127.final.y2023_spring.p1_5
