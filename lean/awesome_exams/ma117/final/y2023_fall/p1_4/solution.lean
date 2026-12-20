module

public import awesome_exams.ma117.final.y2023_fall.p1_4.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Separation.CompletelyRegular
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Set
open scoped Interval

namespace awesome_exams.ma117.final.y2023_fall.p1_4

public section

private lemma integrand1_4_continuousOn_Ioi (k : ℝ) :
    ContinuousOn (integrand1_4 k) (Set.Ioi (0 : ℝ)) := by
  intro x hx
  have hxpos : 0 < x := hx
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hp : ContinuousAt (fun y : ℝ => Real.rpow y (k + (1 / 2 : ℝ))) x := by
    have h := continuousAt_id.rpow_const (x := x) (p := k + (1 / 2 : ℝ)) (Or.inl hxne)
    convert h using 1
    funext y
    simp [Real.rpow_eq_pow]
  have hq : ContinuousAt (fun y : ℝ => Real.rpow y (k - (1 / 2 : ℝ))) x := by
    have h := continuousAt_id.rpow_const (x := x) (p := k - (1 / 2 : ℝ)) (Or.inl hxne)
    convert h using 1
    funext y
    simp [Real.rpow_eq_pow]
  have hden : ContinuousAt (fun y : ℝ => Real.rpow y (k + (1 / 2 : ℝ)) *
      (1 + Real.rpow y (k - (1 / 2 : ℝ)))) x := by
    have h1 := hp.mul ((continuousAt_const (x := x) (y := (1 : ℝ))).add hq)
    convert h1 using 1
  have hnum : ContinuousAt (fun y : ℝ => Real.arctan y) x :=
    Real.continuous_arctan.continuousAt
  have hden_ne : (fun y : ℝ => Real.rpow y (k + (1 / 2 : ℝ)) *
      (1 + Real.rpow y (k - (1 / 2 : ℝ)))) x ≠ 0 := by
    dsimp
    have h1 : 0 < Real.rpow x (k + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hxpos _
    have h2 : 0 < 1 + Real.rpow x (k - (1 / 2 : ℝ)) := by
      have h3 : 0 < Real.rpow x (k - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hxpos _
      linarith
    exact (mul_pos h1 h2).ne'
  have hdiv := hnum.div hden hden_ne
  convert hdiv.continuousWithinAt using 1
  funext y
  simp [integrand1_4, Real.rpow_eq_pow]

private lemma integrand1_4_pos (k x : ℝ) (hx : 0 < x) : 0 < integrand1_4 k x := by
  unfold integrand1_4
  apply div_pos
  · exact Real.arctan_pos.mpr hx
  · apply mul_pos
    · exact Real.rpow_pos_of_pos hx _
    · have h := Real.rpow_pos_of_pos hx (k - (1 / 2 : ℝ))
      exact add_pos zero_lt_one h

private lemma half_le_arctan_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x / 2 ≤ Real.arctan x := by
  have hx0 : 0 < x := hx.1
  have hden : Continuous fun t : ℝ => (1 : ℝ) + t ^ 2 := by fun_prop
  have hcont : Continuous fun t : ℝ => (1 : ℝ) / (1 + t ^ 2) := by
    apply Continuous.div continuous_const hden
    intro t
    positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := by
    intro t ht
    exact Real.hasDerivAt_arctan t
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 2)) volume (0 : ℝ) x :=
    hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hconst_cont : Continuous fun _ : ℝ => (1 / 2 : ℝ) := continuous_const
  have hint_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume (0 : ℝ) x :=
    hconst_cont.intervalIntegrable _ _
  have hmono : (∫ t in (0 : ℝ)..x, (1 / 2 : ℝ)) ≤
      ∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hx0) hint_const hint
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htle : t ≤ x := ht.2
    have ht1 : t ≤ 1 := by linarith [hx.2]
    have ht2 : t ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    have hdenpos' : 0 < 1 + t ^ 2 := by positivity
    have hle : 1 + t ^ 2 ≤ 2 := by linarith
    exact one_div_le_one_div_of_le hdenpos' hle
  have hval : (∫ t in (0 : ℝ)..x, (1 / 2 : ℝ)) = x / 2 := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [hval, hFTC] at hmono
  simpa [Real.arctan_zero] using hmono

private lemma integrableOn_const_mul_rpow_Ioi_iff {c a s : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun x : ℝ => c * Real.rpow x s) (Set.Ioi a) ↔
      IntegrableOn (fun x : ℝ => Real.rpow x s) (Set.Ioi a) := by
  constructor
  · intro h
    have hI : Integrable (fun x : ℝ => c * Real.rpow x s) (volume.restrict (Set.Ioi a)) := h
    have h1I : Integrable (fun x : ℝ => c⁻¹ * (c * Real.rpow x s))
        (volume.restrict (Set.Ioi a)) := hI.const_mul c⁻¹
    have h1 : IntegrableOn (fun x : ℝ => c⁻¹ * (c * Real.rpow x s)) (Set.Ioi a) := h1I
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro h
    have hI : Integrable (fun x : ℝ => Real.rpow x s) (volume.restrict (Set.Ioi a)) := h
    exact hI.const_mul c

private lemma not_integrableOn_Ioi_const_mul_rpow {c a s : ℝ} (hc : c ≠ 0) (hs : -1 ≤ s) :
    ¬ IntegrableOn (fun x : ℝ => c * Real.rpow x s) (Set.Ioi a) := by
  intro h
  apply not_integrableOn_Ioi_rpow_of_neg_one_le hs
  exact (integrableOn_const_mul_rpow_Ioi_iff (a := a) (s := s) hc).mp h

private lemma integrableOn_const_mul_rpow_Ioo_iff {c s t : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun x : ℝ => c * Real.rpow x s) (Set.Ioo (0 : ℝ) t) ↔
      IntegrableOn (fun x : ℝ => Real.rpow x s) (Set.Ioo (0 : ℝ) t) := by
  constructor
  · intro h
    have hI : Integrable (fun x : ℝ => c * Real.rpow x s)
        (volume.restrict (Set.Ioo (0 : ℝ) t)) := h
    have h1I : Integrable (fun x : ℝ => c⁻¹ * (c * Real.rpow x s))
        (volume.restrict (Set.Ioo (0 : ℝ) t)) := hI.const_mul c⁻¹
    have h1 : IntegrableOn (fun x : ℝ => c⁻¹ * (c * Real.rpow x s)) (Set.Ioo (0 : ℝ) t) := h1I
    refine h1.congr_fun ?_ measurableSet_Ioo
    intro x hx
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro h
    have hI : Integrable (fun x : ℝ => Real.rpow x s) (volume.restrict (Set.Ioo (0 : ℝ) t)) := h
    exact hI.const_mul c

private lemma not_integrableOn_Ioo_const_mul_rpow {c s t : ℝ} (hc : c ≠ 0)
    (ht : 0 < t) (hs : ¬ (-1 : ℝ) < s) :
    ¬ IntegrableOn (fun x : ℝ => c * Real.rpow x s) (Set.Ioo (0 : ℝ) t) := by
  intro h
  have h' : IntegrableOn (fun x : ℝ => Real.rpow x s) (Set.Ioo (0 : ℝ) t) :=
    (integrableOn_const_mul_rpow_Ioo_iff (t := t) (s := s) hc).mp h
  have h'' : IntegrableOn (fun x : ℝ => x ^ s) (Set.Ioo (0 : ℝ) t) := by
    simpa [Real.rpow_eq_pow] using h'
  exact hs ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp h'')

private lemma integrableOn_of_nonneg_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : IntegrableOn g s) (hf : AEStronglyMeasurable f (volume.restrict s))
    (h : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ g x) : IntegrableOn f s := by
  change Integrable f (volume.restrict s)
  refine Integrable.mono' (show Integrable g (volume.restrict s) from hg) hf ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hx' := h x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx'.1]
  exact hx'.2

private lemma not_integrableOn_of_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : AEStronglyMeasurable g (volume.restrict s))
    (h : ∀ x ∈ s, 0 ≤ g x ∧ g x ≤ f x)
    (hg_not : ¬ IntegrableOn g s) : ¬ IntegrableOn f s := by
  intro hf_int
  exact hg_not (integrableOn_of_nonneg_le hs hf_int hg h)

private lemma integrableOn_near_zero (k : ℝ) (hk2 : k < 3 / 2) :
    IntegrableOn (integrand1_4 k) (Set.Ioc (0 : ℝ) 1) := by
  set r : ℝ := 1 / 2 - k
  have hr : -1 < r := by dsimp [r]; linarith
  have hg_rpow : IntegrableOn (fun x : ℝ => Real.rpow x r) (Set.Ioo (0 : ℝ) 1) := by
    have h' : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr
    simpa [Real.rpow_eq_pow] using h'
  have hcontIoo : ContinuousOn (integrand1_4 k) (Set.Ioo (0 : ℝ) 1) :=
    (integrand1_4_continuousOn_Ioi k).mono (fun x hx => hx.1)
  have hmeas : AEStronglyMeasurable (integrand1_4 k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hcontIoo.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ integrand1_4 k x ∧ integrand1_4 k x ≤ Real.rpow x r := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hf_nonneg : 0 ≤ integrand1_4 k x := le_of_lt (integrand1_4_pos k x hx0)
    have hxp_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxq_pos : 0 < Real.rpow x (k - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hden_ge : Real.rpow x (k + (1 / 2 : ℝ)) ≤
        Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ))) := by
      have h1 : 1 ≤ 1 + Real.rpow x (k - (1 / 2 : ℝ)) := by linarith
      simpa using mul_le_mul_of_nonneg_left h1 hxp_pos.le
    have hden_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) *
        (1 + Real.rpow x (k - (1 / 2 : ℝ))) := by
      exact mul_pos hxp_pos (by linarith)
    have hnum_le : Real.arctan x ≤ x := Real.arctan_le_self hx0.le
    have h1 : integrand1_4 k x ≤ x / Real.rpow x (k + (1 / 2 : ℝ)) := by
      unfold integrand1_4
      calc Real.arctan x / (Real.rpow x (k + (1 / 2 : ℝ)) *
              (1 + Real.rpow x (k - (1 / 2 : ℝ))))
          ≤ x / (Real.rpow x (k + (1 / 2 : ℝ)) *
              (1 + Real.rpow x (k - (1 / 2 : ℝ)))) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ x / Real.rpow x (k + (1 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left hx0.le hxp_pos hden_ge
    have h2 : x / Real.rpow x (k + (1 / 2 : ℝ)) = Real.rpow x r := by
      have hsub := Real.rpow_sub hx0 1 (k + (1 / 2 : ℝ))
      rw [Real.rpow_one] at hsub
      dsimp [r]
      rw [← hsub]
      congr 1
      ring
    exact ⟨hf_nonneg, h1.trans_eq h2⟩
  have hIoo : IntegrableOn (integrand1_4 k) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_of_nonneg_le measurableSet_Ioo hg_rpow hmeas hbound
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hIoo

private lemma integrableOn_near_infty (k : ℝ) (hk : (1 / 2 : ℝ) < k) :
    IntegrableOn (integrand1_4 k) (Set.Ioi 1) := by
  set r : ℝ := -2 * k
  have hr : r < -1 := by dsimp [r]; linarith
  have hg_rpow : IntegrableOn (fun x : ℝ => Real.rpow x r) (Set.Ioi 1) := by
    have h' : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt hr zero_lt_one
    simpa [Real.rpow_eq_pow] using h'
  have hg : IntegrableOn (fun x : ℝ => (Real.pi / 2) * Real.rpow x r) (Set.Ioi 1) := by
    have hI : Integrable (fun x : ℝ => Real.rpow x r) (volume.restrict (Set.Ioi 1)) := hg_rpow
    exact hI.const_mul (Real.pi / 2)
  have hcont : ContinuousOn (integrand1_4 k) (Set.Ioi 1) :=
    (integrand1_4_continuousOn_Ioi k).mono (fun x hx => by
      change (0 : ℝ) < x
      exact zero_lt_one.trans hx)
  have hmeas : AEStronglyMeasurable (integrand1_4 k) (volume.restrict (Set.Ioi 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ x ∈ Set.Ioi (1 : ℝ),
      0 ≤ integrand1_4 k x ∧ integrand1_4 k x ≤ (Real.pi / 2) * Real.rpow x r := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hf_nonneg : 0 ≤ integrand1_4 k x := le_of_lt (integrand1_4_pos k x hx0)
    have hxp_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hden_eq : Real.rpow x (k + (1 / 2 : ℝ)) * Real.rpow x (k - (1 / 2 : ℝ)) =
        Real.rpow x (2 * k) := by
      have hpadd : k + (1 / 2 : ℝ) + (k - (1 / 2 : ℝ)) = 2 * k := by ring
      change x ^ (k + (1 / 2 : ℝ)) * x ^ (k - (1 / 2 : ℝ)) = x ^ (2 * k)
      rw [← Real.rpow_add hx0, hpadd]
    have hden_ge : Real.rpow x (2 * k) ≤
        Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ))) := by
      have h1 : Real.rpow x (k - (1 / 2 : ℝ)) ≤ 1 + Real.rpow x (k - (1 / 2 : ℝ)) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hxp_pos.le
      rwa [hden_eq] at h2
    have hden_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) *
        (1 + Real.rpow x (k - (1 / 2 : ℝ))) := by
      have hqpos : 0 < Real.rpow x (k - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      exact mul_pos hxp_pos (by linarith)
    have hnum_le : Real.arctan x ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two x)
    have h1 : integrand1_4 k x ≤ (Real.pi / 2) /
        (Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ)))) := by
      unfold integrand1_4
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have h2 : (Real.pi / 2) /
        (Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ)))) ≤
        (Real.pi / 2) / Real.rpow x (2 * k) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx0 _) hden_ge
    have h3 : (Real.pi / 2) / Real.rpow x (2 * k) =
        (Real.pi / 2) * Real.rpow x r := by
      dsimp [r]
      rw [show (-2 * k : ℝ) = -(2 * k) by ring]
      rw [Real.rpow_neg hx0.le, div_eq_mul_inv]
    exact ⟨hf_nonneg, (h1.trans h2).trans_eq h3⟩
  exact integrableOn_of_nonneg_le measurableSet_Ioi hg hmeas hbound

private lemma continuousOn_rpow_of_pos (s : ℝ) {t : Set ℝ} (ht : t ⊆ Set.Ioi (0 : ℝ)) :
    ContinuousOn (fun x : ℝ => Real.rpow x s) t := by
  intro x hx
  have hxpos : 0 < x := ht hx
  have h := continuousAt_id.rpow_const (x := x) (p := s) (Or.inl (ne_of_gt hxpos))
  convert h.continuousWithinAt using 1
  funext y
  simp [Real.rpow_eq_pow]

private lemma continuousOn_const_mul_rpow (c s : ℝ) {t : Set ℝ} (ht : t ⊆ Set.Ioi (0 : ℝ)) :
    ContinuousOn (fun x : ℝ => c * Real.rpow x s) t := by
  have h1 := (continuousOn_const (c := c)).mul (continuousOn_rpow_of_pos s ht)
  convert h1 using 1

private lemma not_integrableOn_near_zero (k : ℝ) (hk : (3 / 2 : ℝ) ≤ k) :
    ¬ IntegrableOn (integrand1_4 k) (Set.Ioo (0 : ℝ) 1) := by
  set r : ℝ := 1 / 2 - k
  have hr : r ≤ -1 := by dsimp [r]; linarith
  have hq_nonneg : 0 ≤ k - (1 / 2 : ℝ) := by linarith
  have hg_nonint : ¬ IntegrableOn (fun x : ℝ => (1 / 4 : ℝ) * Real.rpow x r)
      (Set.Ioo (0 : ℝ) 1) :=
    not_integrableOn_Ioo_const_mul_rpow (c := (1 / 4 : ℝ)) (s := r) (t := 1)
      (by norm_num) zero_lt_one (not_lt.mpr hr)
  have hg_meas : AEStronglyMeasurable (fun x : ℝ => (1 / 4 : ℝ) * Real.rpow x r)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (continuousOn_const_mul_rpow (1 / 4 : ℝ) r (fun x hx => by
      rw [Set.mem_Ioo] at hx
      exact hx.1)).aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (1 / 4 : ℝ) * Real.rpow x r ∧
        (1 / 4 : ℝ) * Real.rpow x r ≤ integrand1_4 k x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := le_of_lt hx.2
    have hrpow_pos : 0 < Real.rpow x r := Real.rpow_pos_of_pos hx0 r
    have hg_nonneg : 0 ≤ (1 / 4 : ℝ) * Real.rpow x r := by positivity
    have hxp_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxq_pos : 0 < Real.rpow x (k - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxq_le : Real.rpow x (k - (1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one hx0.le hx1 hq_nonneg
    have hden_le : Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ))) ≤
        2 * Real.rpow x (k + (1 / 2 : ℝ)) := by
      have h1 : 1 + Real.rpow x (k - (1 / 2 : ℝ)) ≤ 2 := by linarith
      calc Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ)))
          ≤ Real.rpow x (k + (1 / 2 : ℝ)) * 2 := mul_le_mul_of_nonneg_left h1 hxp_pos.le
        _ = 2 * Real.rpow x (k + (1 / 2 : ℝ)) := by ring
    have hden_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) *
        (1 + Real.rpow x (k - (1 / 2 : ℝ))) :=
      mul_pos hxp_pos (by linarith)
    have hnum_ge : x / 2 ≤ Real.arctan x := half_le_arctan_of_mem_Ioo hx
    have hhalf_nonneg : 0 ≤ x / 2 := by positivity
    have step1 : (x / 2) / (2 * Real.rpow x (k + (1 / 2 : ℝ))) ≤
        (x / 2) / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) :=
      div_le_div_of_nonneg_left hhalf_nonneg hden_pos hden_le
    have step2 : (x / 2) / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) ≤
        Real.arctan x / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) :=
      div_le_div_of_nonneg_right hnum_ge hden_pos.le
    have heq : (x / 2) / (2 * Real.rpow x (k + (1 / 2 : ℝ))) =
        (1 / 4 : ℝ) * Real.rpow x r := by
      have hxpow : x / Real.rpow x (k + (1 / 2 : ℝ)) = Real.rpow x r := by
        have hsub := Real.rpow_sub hx0 1 (k + (1 / 2 : ℝ))
        rw [Real.rpow_one] at hsub
        dsimp [r]
        rw [← hsub]
        congr 1
        ring
      calc (x / 2) / (2 * Real.rpow x (k + (1 / 2 : ℝ)))
          = (1 / 4 : ℝ) * (x / Real.rpow x (k + (1 / 2 : ℝ))) := by
            field_simp [hxp_pos.ne']
            ring
        _ = (1 / 4 : ℝ) * Real.rpow x r := by rw [hxpow]
    have hfx_ge : (1 / 4 : ℝ) * Real.rpow x r ≤ integrand1_4 k x := by
      rw [← heq]
      exact step1.trans step2
    exact ⟨hg_nonneg, hfx_ge⟩
  exact not_integrableOn_of_le measurableSet_Ioo hg_meas hbound hg_nonint

private lemma not_integrableOn_near_infty (k : ℝ) (hk : k ≤ (1 / 2 : ℝ)) :
    ¬ IntegrableOn (integrand1_4 k) (Set.Ioi 1) := by
  have hq_nonpos : k - (1 / 2 : ℝ) ≤ 0 := by linarith
  have hg_nonint : ¬ IntegrableOn
      (fun x : ℝ => (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ)))) (Set.Ioi 1) :=
    not_integrableOn_Ioi_const_mul_rpow (c := Real.pi / 8) (a := 1)
      (s := -(k + (1 / 2 : ℝ))) (by positivity)
      (by linarith)
  have hg_meas : AEStronglyMeasurable
      (fun x : ℝ => (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))))
      (volume.restrict (Set.Ioi 1)) :=
    (continuousOn_const_mul_rpow (Real.pi / 8) (-(k + (1 / 2 : ℝ)))
      (fun x hx => by
        rw [Set.mem_Ioi] at hx
        exact lt_trans zero_lt_one hx)).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ x ∈ Set.Ioi (1 : ℝ),
      0 ≤ (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))) ∧
        (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))) ≤ integrand1_4 k x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hxge : 1 ≤ x := le_of_lt hx1
    have hg_nonneg : 0 ≤ (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))) := by
      have hp : 0 < Real.rpow x (-(k + (1 / 2 : ℝ))) :=
        Real.rpow_pos_of_pos hx0 (-(k + (1 / 2 : ℝ)))
      exact mul_nonneg (by positivity) hp.le
    have hxp_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxq_pos : 0 < Real.rpow x (k - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxq_le : Real.rpow x (k - (1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hxge hq_nonpos
    have hden_le : Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ))) ≤
        2 * Real.rpow x (k + (1 / 2 : ℝ)) := by
      have h1 : 1 + Real.rpow x (k - (1 / 2 : ℝ)) ≤ 2 := by linarith
      calc Real.rpow x (k + (1 / 2 : ℝ)) * (1 + Real.rpow x (k - (1 / 2 : ℝ)))
          ≤ Real.rpow x (k + (1 / 2 : ℝ)) * 2 := mul_le_mul_of_nonneg_left h1 hxp_pos.le
        _ = 2 * Real.rpow x (k + (1 / 2 : ℝ)) := by ring
    have hden_pos : 0 < Real.rpow x (k + (1 / 2 : ℝ)) *
        (1 + Real.rpow x (k - (1 / 2 : ℝ))) :=
      mul_pos hxp_pos (by linarith)
    have harctan_ge : Real.pi / 4 ≤ Real.arctan x := by
      have hmono := Real.arctan_strictMono.monotone hxge
      simpa [Real.arctan_one] using hmono
    have step1 : (Real.pi / 4) / (2 * Real.rpow x (k + (1 / 2 : ℝ))) ≤
        (Real.pi / 4) / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have step2 : (Real.pi / 4) / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) ≤
        Real.arctan x / (Real.rpow x (k + (1 / 2 : ℝ)) *
          (1 + Real.rpow x (k - (1 / 2 : ℝ)))) :=
      div_le_div_of_nonneg_right harctan_ge hden_pos.le
    have heq : (Real.pi / 4) / (2 * Real.rpow x (k + (1 / 2 : ℝ))) =
        (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))) := by
      have hneg : Real.rpow x (-(k + (1 / 2 : ℝ))) = (Real.rpow x (k + (1 / 2 : ℝ)))⁻¹ :=
        Real.rpow_neg hx0.le (k + (1 / 2 : ℝ))
      rw [hneg]
      field_simp [hxp_pos.ne']
      ring
    have hfx_ge : (Real.pi / 8) * Real.rpow x (-(k + (1 / 2 : ℝ))) ≤ integrand1_4 k x := by
      rw [← heq]
      exact step1.trans step2
    exact ⟨hg_nonneg, hfx_ge⟩
  exact not_integrableOn_of_le measurableSet_Ioi hg_meas hbound hg_nonint

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  intro k
  constructor
  · intro hk
    constructor
    · by_contra hle
      have hkle : k ≤ (1 / 2 : ℝ) := le_of_not_gt hle
      apply not_integrableOn_near_infty k hkle
      exact hk.mono_set (fun x hx => by
        rw [Set.mem_Ioi] at hx ⊢
        exact lt_trans zero_lt_one hx)
    · by_contra hge
      have hkge : (3 / 2 : ℝ) ≤ k := le_of_not_gt hge
      apply not_integrableOn_near_zero k hkge
      exact hk.mono_set (fun x hx => by
        rw [Set.mem_Ioo] at hx
        rw [Set.mem_Ioi]
        exact hx.1)
  · intro hk
    obtain ⟨hk1, hk2⟩ := hk
    have hnear0 : IntegrableOn (integrand1_4 k) (Set.Ioc (0 : ℝ) 1) :=
      integrableOn_near_zero k hk2
    have htail : IntegrableOn (integrand1_4 k) (Set.Ioi 1) :=
      integrableOn_near_infty k hk1
    have hunion : IntegrableOn (integrand1_4 k) (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1) :=
      IntegrableOn.union hnear0 htail
    have hset : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi 0 := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_union] at hx
        rcases hx with hx | hx
        · rw [Set.mem_Ioc] at hx
          rw [Set.mem_Ioi]
          exact hx.1
        · rw [Set.mem_Ioi] at hx
          rw [Set.mem_Ioi]
          exact lt_trans zero_lt_one hx
      · intro hx
        rw [Set.mem_union]
        rw [Set.mem_Ioi] at hx
        by_cases hxle : x ≤ 1
        · left
          rw [Set.mem_Ioc]
          exact ⟨hx, hxle⟩
        · right
          rw [Set.mem_Ioi]
          exact lt_of_not_ge hxle
    rwa [hset] at hunion

end

end awesome_exams.ma117.final.y2023_fall.p1_4
