module

public import awesome_exams.ma127.final.y2020_spring.p2_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p2_1

open MeasureTheory Filter Set
open scoped Topology

public section

private def Fp (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => f p.1 p.2

private noncomputable def Hf (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1 + 1) p.2

private def disk0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

private lemma interval_eq_setIntegral_Icc (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, g x) = ∫ x in Set.Icc a b, g x := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma region_measurable : MeasurableSet region2_1 := by
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 - 1) ^ 2 + p.2 ^ 2) := by fun_prop
  have hset : region2_1 = (fun p : ℝ × ℝ => (p.1 - 1) ^ 2 + p.2 ^ 2) ⁻¹' Set.Iic 1 := by
    ext p
    simp [region2_1]
  rw [hset]
  exact measurableSet_Iic.preimage hcont.measurable

private lemma disk0_measurable : MeasurableSet disk0 := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hset : disk0 = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ⁻¹' Set.Iic 1 := by
    ext p
    simp [disk0]
  rw [hset]
  exact measurableSet_Iic.preimage hcont.measurable

private lemma region_subset_Q :
    region2_1 ⊆ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  intro p hp
  have hp' : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
  have hy2 : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 - 1)]
  have hyabs : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one p.2).mp hy2
  have hy := abs_le.mp hyabs
  have hx2 : (p.1 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have hxabs : |p.1 - 1| ≤ 1 := (sq_le_one_iff_abs_le_one (p.1 - 1)).mp hx2
  have hx := abs_le.mp hxabs
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

private lemma slice_x {f : ℝ → ℝ → ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2) :
    (∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)), f x y) =
      ∫ y in Set.Icc (-1 : ℝ) 1,
        region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y) := by
  let h : ℝ := Real.sqrt (2 * x - x ^ 2)
  have hrad : 0 ≤ 2 * x - x ^ 2 := by
    have hfac : 2 * x - x ^ 2 = x * (2 - x) := by ring
    rw [hfac]
    exact mul_nonneg hx0 (by linarith)
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = 2 * x - x ^ 2 := Real.sq_sqrt hrad
  have hh_le1 : h ≤ 1 := by
    have hrad_le : 2 * x - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
    calc
      h = Real.sqrt (2 * x - x ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrad_le
      _ = 1 := by simp
  have hiff : ∀ y : ℝ, y ∈ Set.Icc (-h) h ↔ (x, y) ∈ region2_1 := by
    intro y
    constructor
    · intro hy
      have hy2 : y ^ 2 ≤ h ^ 2 := by
        have ha : |y| ≤ h := abs_le.mpr hy
        have hp := pow_le_pow_left₀ (abs_nonneg y) ha 2
        rwa [sq_abs] at hp
      rw [hh_sq] at hy2
      have hr : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by
        have hxeq : 1 - (x - 1) ^ 2 = 2 * x - x ^ 2 := by ring
        nlinarith [hy2, hxeq]
      exact hr
    · intro hmem
      have hmem' : (x - 1) ^ 2 + y ^ 2 ≤ 1 := hmem
      have hy2 : y ^ 2 ≤ h ^ 2 := by
        rw [hh_sq]
        nlinarith [hmem']
      have hsq := (sq_le_sq (a := y) (b := h)).mp hy2
      rw [abs_of_nonneg hh0] at hsq
      exact abs_le.mp hsq
  have hind : ∀ y : ℝ,
      region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y) =
        (Set.Icc (-h) h).indicator (fun y : ℝ => f x y) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (-h) h
    · have hmem : (x, y) ∈ region2_1 := (hiff y).mp hy
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
    · have hmem : (x, y) ∉ region2_1 := fun h' => hy ((hiff y).mpr h')
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
  change (∫ y in (-h)..h, f x y) =
    ∫ y in Set.Icc (-1 : ℝ) 1,
      region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y)
  rw [interval_eq_setIntegral_Icc (fun y : ℝ => f x y) (by linarith : -h ≤ h)]
  have hcongr : (fun y : ℝ => region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y)) =
      (Set.Icc (-h) h).indicator (fun y : ℝ => f x y) := by
    funext y
    exact hind y
  rw [hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (-h) h = Set.Icc (-h) h := by
    apply Set.inter_eq_right.mpr
    intro y hy
    exact ⟨by linarith [hy.1, hh_le1], by linarith [hy.2, hh_le1]⟩
  rw [hinter]

private lemma slice_y {f : ℝ → ℝ → ℝ} {y : ℝ} (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    (∫ x in (1 - Real.sqrt (1 - y ^ 2))..(1 + Real.sqrt (1 - y ^ 2)), f x y) =
      ∫ x in Set.Icc (0 : ℝ) 2,
        region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y) := by
  let k : ℝ := Real.sqrt (1 - y ^ 2)
  have hrad : 0 ≤ 1 - y ^ 2 := by
    have hfac : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk_sq : k ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hrad
  have hk_le1 : k ≤ 1 := by
    have hrad_le : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    calc
      k = Real.sqrt (1 - y ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrad_le
      _ = 1 := by simp
  have hiff : ∀ x : ℝ, x ∈ Set.Icc (1 - k) (1 + k) ↔ (x, y) ∈ region2_1 := by
    intro x
    constructor
    · intro hx
      have habs : |x - 1| ≤ k := by
        apply abs_le.mpr
        constructor <;> linarith [hx.1, hx.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg (x - 1)) habs 2
      rw [sq_abs, hk_sq] at hsq
      have hr : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by linarith
      exact hr
    · intro hmem
      have hmem' : (x - 1) ^ 2 + y ^ 2 ≤ 1 := hmem
      have hsq : (x - 1) ^ 2 ≤ k ^ 2 := by rw [hk_sq]; linarith [hmem']
      have hle := (sq_le_sq (a := x - 1) (b := k)).mp hsq
      rw [abs_of_nonneg hk0] at hle
      have habs := abs_le.mp hle
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hind : ∀ x : ℝ,
      region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y) =
        (Set.Icc (1 - k) (1 + k)).indicator (fun x : ℝ => f x y) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 - k) (1 + k)
    · have hmem : (x, y) ∈ region2_1 := (hiff x).mp hx
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
    · have hmem : (x, y) ∉ region2_1 := fun h' => hx ((hiff x).mpr h')
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx]
  change (∫ x in (1 - k)..(1 + k), f x y) =
    ∫ x in Set.Icc (0 : ℝ) 2,
      region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y)
  rw [interval_eq_setIntegral_Icc (fun x : ℝ => f x y) (by linarith : 1 - k ≤ 1 + k)]
  have hcongr : (fun x : ℝ => region2_1.indicator (fun p : ℝ × ℝ => f p.1 p.2) (x, y)) =
      (Set.Icc (1 - k) (1 + k)).indicator (fun x : ℝ => f x y) := by
    funext x
    exact hind x
  rw [hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Icc (0 : ℝ) 2 ∩ Set.Icc (1 - k) (1 + k) = Set.Icc (1 - k) (1 + k) := by
    apply Set.inter_eq_right.mpr
    intro x hx
    exact ⟨by linarith [hx.1, hk_le1], by linarith [hx.2, hk_le1]⟩
  rw [hinter]

private lemma optionA_eq_region {f : ℝ → ℝ → ℝ} (hf : Continuous2_1 f) :
    optionA2_1 f = ∫ p in region2_1, Fp f p := by
  have hcont : Continuous (Fp f) := hf
  have hFintQ : IntegrableOn (Fp f)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hIntInd : IntegrableOn (region2_1.indicator (Fp f))
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) volume :=
    hFintQ.indicator region_measurable
  unfold optionA2_1
  rw [interval_eq_setIntegral_Icc
    (fun x : ℝ => ∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)), f x y)
    (by norm_num : (0 : ℝ) ≤ 2)]
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 2,
      (∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)), f x y) =
        ∫ y in Set.Icc (-1 : ℝ) 1, region2_1.indicator (Fp f) (x, y) := by
    intro x hx
    exact slice_x hx.1 hx.2
  rw [setIntegral_congr_fun measurableSet_Icc hinner]
  rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
  rw [← MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := region2_1.indicator (Fp f)) hIntInd]
  rw [setIntegral_indicator region_measurable, Set.inter_eq_right.mpr region_subset_Q]

private lemma optionB_eq_region {f : ℝ → ℝ → ℝ} (hf : Continuous2_1 f) :
    optionB2_1 f = ∫ p in region2_1, Fp f p := by
  let g : ℝ × ℝ → ℝ := region2_1.indicator (Fp f)
  have hcont : Continuous (Fp f) := hf
  have hFintQ : IntegrableOn (Fp f)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hIntInd : IntegrableOn g (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) volume :=
    hFintQ.indicator region_measurable
  unfold optionB2_1
  rw [interval_eq_setIntegral_Icc
    (fun y : ℝ =>
      ∫ x in (1 - Real.sqrt (1 - y ^ 2))..(1 + Real.sqrt (1 - y ^ 2)), f x y)
    (by norm_num : (-1 : ℝ) ≤ 1)]
  have hinner : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∫ x in (1 - Real.sqrt (1 - y ^ 2))..(1 + Real.sqrt (1 - y ^ 2)), f x y) =
        ∫ x in Set.Icc (0 : ℝ) 2, region2_1.indicator (Fp f) (x, y) := by
    intro y hy
    exact slice_y hy.1 hy.2
  rw [setIntegral_congr_fun measurableSet_Icc hinner]
  have hIntSwap : IntegrableOn (g ∘ Prod.swap)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2) volume := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ] at hIntInd ⊢
    exact hIntInd.swap
  have h1 : ∫ y in Set.Icc (-1 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 2, g (x, y) =
      ∫ z in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2, (g ∘ Prod.swap) z := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
    exact (MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := g ∘ Prod.swap) hIntSwap).symm
  have h2 : ∫ z in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2, (g ∘ Prod.swap) z =
      ∫ z in Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1, g z := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_swap (Set.Icc (0 : ℝ) 2) (Set.Icc (-1 : ℝ) 1) g
  rw [h1, h2]
  rw [setIntegral_indicator region_measurable, Set.inter_eq_right.mpr region_subset_Q]

private lemma integral_region_eq_disk0 {f : ℝ → ℝ → ℝ} (_hf : Continuous2_1 f) :
    (∫ p in region2_1, Fp f p) = ∫ p in disk0, Hf f p := by
  have hp_sub : ∀ p : ℝ × ℝ, p - ((1 : ℝ), (0 : ℝ)) = (p.1 - 1, p.2) := by
    intro p
    ext <;> simp
  have hind : ∀ p : ℝ × ℝ,
      region2_1.indicator (Fp f) p = disk0.indicator (Hf f) (p - ((1 : ℝ), (0 : ℝ))) := by
    intro p
    by_cases hp : p ∈ region2_1
    · have hp' : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
      have hq : p - ((1 : ℝ), (0 : ℝ)) ∈ disk0 := by
        rw [hp_sub p]
        simpa [disk0] using hp'
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq, hp_sub p]
      unfold Hf Fp
      simp
    · have hp' : ¬((p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1) := hp
      have hq : p - ((1 : ℝ), (0 : ℝ)) ∉ disk0 := by
        intro hmem
        rw [hp_sub p] at hmem
        exact hp' hmem
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq]
  calc
    (∫ p in region2_1, Fp f p)
        = ∫ p, region2_1.indicator (Fp f) p := (integral_indicator region_measurable).symm
    _ = ∫ p, disk0.indicator (Hf f) (p - ((1 : ℝ), (0 : ℝ))) := by
          apply MeasureTheory.integral_congr_ae
          exact Eventually.of_forall hind
    _ = ∫ p, disk0.indicator (Hf f) p :=
          integral_sub_right_eq_self (disk0.indicator (Hf f)) ((1 : ℝ), (0 : ℝ))
    _ = ∫ p in disk0, Hf f p := integral_indicator disk0_measurable

private lemma Kf_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous2_1 f) :
    Continuous (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q)) := by
  have hF : Continuous (Fp f) := hf
  have hsymm : Continuous (fun q : ℝ × ℝ => polarCoord.symm q) :=
    continuous_polarCoord_symm
  have hmap : Continuous (fun q : ℝ × ℝ =>
      ((polarCoord.symm q).1 + 1, (polarCoord.symm q).2)) := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp hsymm).add continuous_const
    · exact continuous_snd.comp hsymm
  have hH : Continuous (fun q : ℝ × ℝ => Hf f (polarCoord.symm q)) :=
    hF.comp hmap
  have hfirst : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
  have hmul := hfirst.mul hH
  convert hmul using 1

private lemma disk0_polar_mem {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ disk0 ↔ q.1 ≤ 1 := by
  have hqr : 0 < q.1 := hq.1
  rw [polarCoord_symm_apply]
  have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq q.2
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc
      (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [hcs, mul_one]
  constructor
  · intro hmem
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 1 := hmem
    rw [hsq] at hmem'
    by_contra hle
    have hgt : 1 < q.1 := lt_of_not_ge hle
    nlinarith [hqr, hgt]
  · intro hle
    have hmem' : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 ≤ 1 := by
      rw [hsq]
      nlinarith [hqr, hle]
    simpa [disk0] using hmem'

private lemma optionC_eq_disk0 {f : ℝ → ℝ → ℝ} (hf : Continuous2_1 f) :
    optionC2_1 f = ∫ p in disk0, Hf f p := by
  let G : ℝ × ℝ → ℝ := disk0.indicator (Hf f)
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hGint : ∫ p, G p = ∫ p in disk0, Hf f p :=
    integral_indicator disk0_measurable
  have hpolar := integral_comp_polarCoord_symm G
  have hTmeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hSmeas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hKcont_raw := Kf_continuous hf
  have hTS : (∫ q in polarCoord.target, q.1 • G (polarCoord.symm q)) =
      ∫ q in S, q.1 • Hf f (polarCoord.symm q) := by
    have hind : ∀ q ∈ polarCoord.target, q.1 • G (polarCoord.symm q) =
        S.indicator (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q)) q := by
      intro q hq
      dsimp only [G]
      have hqr : 0 < q.1 := hq.1
      have hqθ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
      by_cases hr1 : q.1 ≤ 1
      · have hqS : q ∈ S := ⟨⟨hqr, hr1⟩, hqθ⟩
        have hmem : polarCoord.symm q ∈ disk0 := (disk0_polar_mem hq).mpr hr1
        rw [Set.indicator_of_mem hqS, Set.indicator_of_mem hmem]
      · have hr1' : 1 < q.1 := lt_of_not_ge hr1
        have hqS : q ∉ S := fun h => hr1 h.1.2
        have hmem : polarCoord.symm q ∉ disk0 := fun h => hr1 ((disk0_polar_mem hq).mp h)
        rw [Set.indicator_of_notMem hqS, Set.indicator_of_notMem hmem, smul_zero]
    calc
      (∫ q in polarCoord.target, q.1 • G (polarCoord.symm q))
          = ∫ q in polarCoord.target,
              S.indicator (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q)) q :=
            MeasureTheory.setIntegral_congr_fun hTmeas hind
      _ = ∫ q in polarCoord.target ∩ S,
            (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q)) q :=
            MeasureTheory.setIntegral_indicator hSmeas
      _ = ∫ q in S, q.1 • Hf f (polarCoord.symm q) := by
            have hSsubT : S ⊆ polarCoord.target := by
              intro q hq
              exact ⟨hq.1.1, hq.2⟩
            rw [Set.inter_eq_right.mpr hSsubT]
  have hKintK : IntegrableOn (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hKcont_raw.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)
  have hKintS : IntegrableOn (fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q))
      S ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hKintK.mono_set (by
      intro q hq
      exact ⟨⟨le_of_lt hq.1.1, hq.1.2⟩, ⟨le_of_lt hq.2.1, hq.2.2.le⟩⟩)
  have hKswap_cont : Continuous (fun q : ℝ × ℝ =>
      q.swap.1 • Hf f (polarCoord.symm q.swap)) := by
    have hswap : Continuous (fun q : ℝ × ℝ => q.swap) := by fun_prop
    exact hKcont_raw.comp hswap
  have hKintSwap : IntegrableOn (fun q : ℝ × ℝ =>
      q.swap.1 • Hf f (polarCoord.symm q.swap))
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hKswap_cont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (by
        intro q hq
        exact ⟨⟨le_of_lt hq.1.1, hq.1.2.le⟩, ⟨le_of_lt hq.2.1, hq.2.2⟩⟩)
  have hKprod : (∫ q in S, q.1 • Hf f (polarCoord.symm q)) =
      ∫ r in Set.Ioc (0 : ℝ) 1,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • Hf f (polarCoord.symm (r, θ)) := by
    rw [show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun q : ℝ × ℝ => q.1 • Hf f (polarCoord.symm q)) hKintS
  have hKswap : (∫ r in Set.Ioc (0 : ℝ) 1,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • Hf f (polarCoord.symm (r, θ))) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ r in Set.Ioc (0 : ℝ) 1,
          r • Hf f (polarCoord.symm (r, θ)) := by
    calc
      (∫ r in Set.Ioc (0 : ℝ) 1, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • Hf f (polarCoord.symm (r, θ)))
          = ∫ z in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
              z.1 • Hf f (polarCoord.symm z) := by
            rw [show (volume : Measure (ℝ × ℝ)) =
              (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
            exact (MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ))
              (f := fun z : ℝ × ℝ => z.1 • Hf f (polarCoord.symm z)) hKintS).symm
      _ = ∫ z in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioc (0 : ℝ) 1,
              z.swap.1 • Hf f (polarCoord.symm z.swap) := by
            rw [show (volume : Measure (ℝ × ℝ)) =
              (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
            exact (MeasureTheory.setIntegral_prod_swap
              (s := Set.Ioc (0 : ℝ) 1) (t := Set.Ioo (-Real.pi) Real.pi)
              (f := fun z : ℝ × ℝ => z.1 • Hf f (polarCoord.symm z))).symm
      _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              ∫ r in Set.Ioc (0 : ℝ) 1,
                r • Hf f (polarCoord.symm (r, θ)) := by
            rw [show (volume : Measure (ℝ × ℝ)) =
              (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ]
            exact MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ))
              (ν := (volume : Measure ℝ))
              (f := fun z : ℝ × ℝ => z.swap.1 • Hf f (polarCoord.symm z.swap)) hKintSwap
  have hinterval : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ r in Set.Ioc (0 : ℝ) 1, r • Hf f (polarCoord.symm (r, θ))) =
      ∫ θ in (-Real.pi)..Real.pi,
        ∫ r in (0 : ℝ)..1, r • Hf f (polarCoord.symm (r, θ)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    apply intervalIntegral.integral_congr
    intro θ _
    exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hKf_eval : ∀ r θ : ℝ,
      r • Hf f (polarCoord.symm (r, θ)) =
        f (1 + r * Real.cos θ) (r * Real.sin θ) * r := by
    intro r θ
    rw [polarCoord_symm_apply]
    have harg : r * Real.cos θ + 1 = 1 + r * Real.cos θ := by ring
    simp [Hf, harg, smul_eq_mul]
    ring
  have hperiodic : Function.Periodic
      (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
        f (1 + r * Real.cos θ) (r * Real.sin θ) * r) (2 * Real.pi) := by
    intro θ
    apply intervalIntegral.integral_congr
    intro r _
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hper_eq : (∫ θ in (-Real.pi)..Real.pi,
        ∫ r in (0 : ℝ)..1, f (1 + r * Real.cos θ) (r * Real.sin θ) * r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1, f (1 + r * Real.cos θ) (r * Real.sin θ) * r := by
    have h := hperiodic.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring,
      show ((0 : ℝ) + 2 * Real.pi) = 2 * Real.pi by ring] using h
  calc
    optionC2_1 f
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
            f (1 + r * Real.cos θ) (r * Real.sin θ) * r := by rfl
    _ = ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1,
            f (1 + r * Real.cos θ) (r * Real.sin θ) * r := hper_eq.symm
    _ = ∫ θ in (-Real.pi)..Real.pi,
            ∫ r in (0 : ℝ)..1, r • Hf f (polarCoord.symm (r, θ)) := by
          apply intervalIntegral.integral_congr
          intro θ _
          apply intervalIntegral.integral_congr
          intro r _
          exact (hKf_eval r θ).symm
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ∫ r in Set.Ioc (0 : ℝ) 1, r • Hf f (polarCoord.symm (r, θ)) := hinterval.symm
    _ = ∫ r in Set.Ioc (0 : ℝ) 1,
            ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              r • Hf f (polarCoord.symm (r, θ)) := hKswap.symm
    _ = ∫ q in S, q.1 • Hf f (polarCoord.symm q) := hKprod.symm
    _ = ∫ q in polarCoord.target, q.1 • G (polarCoord.symm q) := hTS.symm
    _ = ∫ p, G p := hpolar
    _ = ∫ p in disk0, Hf f p := hGint

private lemma optionC_eq_region {f : ℝ → ℝ → ℝ} (hf : Continuous2_1 f) :
    optionC2_1 f = ∫ p in region2_1, Fp f p := by
  rw [optionC_eq_disk0 hf]
  exact (integral_region_eq_disk0 hf).symm

private lemma optionA_const_one :
    optionA2_1 (fun _ _ => (1 : ℝ)) = Real.pi := by
  unfold optionA2_1
  have hinner : ∀ x : ℝ,
      (∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)),
        (fun _ _ => (1 : ℝ)) x y) = 2 * Real.sqrt (2 * x - x ^ 2) := by
    intro x
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hcongr : (∫ x in (0 : ℝ)..2,
        ∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)),
          (fun _ _ => (1 : ℝ)) x y) =
      ∫ x in (0 : ℝ)..2, 2 * Real.sqrt (2 * x - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hinner x
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsqrteq : (fun x : ℝ => Real.sqrt (2 * x - x ^ 2)) =
      fun x : ℝ => Real.sqrt (1 - (x - 1) ^ 2) := by
    funext x
    congr 1
    ring
  rw [hsqrteq]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (f := fun u : ℝ => Real.sqrt (1 - u ^ 2)) (a := (0 : ℝ)) (b := 2) (d := 1)
  rw [hcomp]
  have hbounds : (0 : ℝ) - 1 = -1 ∧ (2 : ℝ) - 1 = 1 := by norm_num
  rw [hbounds.1, hbounds.2, integral_sqrt_one_sub_sq]
  ring

private lemma diskIntegral_const_one :
    diskIntegral2_1 (fun _ _ => (1 : ℝ)) = Real.pi := by
  have hA : optionA2_1 (fun _ _ => (1 : ℝ)) = diskIntegral2_1 (fun _ _ => (1 : ℝ)) :=
    optionA_eq_region continuous_const
  rw [← hA]
  exact optionA_const_one

private lemma optionD_const_one :
    optionD2_1 (fun _ _ => (1 : ℝ)) = 2 * Real.pi := by
  unfold optionD2_1
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..(2 * Real.cos θ),
        (fun _ _ => (1 : ℝ)) (r * Real.cos θ) (r * Real.sin θ) * r) =
          2 * Real.cos θ ^ 2 := by
    intro θ
    simp
    ring
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..(2 * Real.cos θ),
          (fun _ _ => (1 : ℝ)) (r * Real.cos θ) (r * Real.sin θ) * r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * Real.cos θ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi]

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  constructor
  · intro f hf
    exact ⟨optionA_eq_region hf, optionB_eq_region hf, optionC_eq_region hf⟩
  · refine ⟨fun _ _ => (1 : ℝ), ?_, ?_⟩
    · unfold Continuous2_1
      exact continuous_const
    · rw [optionD_const_one, diskIntegral_const_one]
      intro h
      nlinarith [Real.pi_pos]

end

end awesome_exams.ma127.final.y2020_spring.p2_1
