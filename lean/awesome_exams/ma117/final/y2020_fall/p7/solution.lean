module

public import awesome_exams.ma117.final.y2020_fall.p7.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Covering.Besicovitch

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p7

open MeasureTheory Filter
open scoped Topology Interval

public section

private noncomputable def D7x (x t : ℝ) : ℝ :=
  t / (2 * Real.sqrt (x + t) * (Real.cos (Real.sqrt (x + t))) ^ 2)

private noncomputable def D7comp (x t t' : ℝ) : ℝ :=
  t' * Real.tan (Real.sqrt (x + t)) +
    t * ((1 / (Real.cos (Real.sqrt (x + t))) ^ 2) *
      ((1 + t') / (2 * Real.sqrt (x + t))))

private lemma hasDerivAt_f7_x {x t : ℝ} (hpos : 0 < x + t)
    (hcos : Real.cos (Real.sqrt (x + t)) ≠ 0) :
    HasDerivAt (fun y : ℝ => f7 y t) (D7x x t) x := by
  have hspos : 0 < Real.sqrt (x + t) := Real.sqrt_pos.mpr hpos
  have hlin : HasDerivAt (fun y : ℝ => y + t) 1 x := by
    simpa using (hasDerivAt_id x).add_const t
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y + t))
      (1 / (2 * Real.sqrt (x + t))) x := by
    have h := hlin.sqrt hpos.ne'
    simpa using h
  have htan : HasDerivAt (fun y : ℝ => Real.tan (Real.sqrt (y + t)))
      ((1 / (Real.cos (Real.sqrt (x + t))) ^ 2) *
        (1 / (2 * Real.sqrt (x + t)))) x := by
    have h := (Real.hasDerivAt_tan hcos).comp x hsqrt
    exact h
  have hmul := htan.const_mul t
  unfold f7 D7x
  refine hmul.congr_deriv ?_
  field_simp [hspos.ne', hcos]

private lemma hasDerivAt_f7_comp {x t t' : ℝ} (hpos : 0 < x + t)
    (hcos : Real.cos (Real.sqrt (x + t)) ≠ 0)
    {τ : ℝ → ℝ} (hτ : HasDerivAt τ t' x) (hτx : τ x = t) :
    HasDerivAt (fun y : ℝ => f7 y (τ y)) (D7comp x t t') x := by
  have hsum : HasDerivAt (fun y : ℝ => y + τ y) (1 + t') x := by
    simpa using (hasDerivAt_id x).fun_add hτ
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y + τ y))
      ((1 + t') / (2 * Real.sqrt (x + τ x))) x := by
    have hne : x + τ x ≠ 0 := by rw [hτx]; exact hpos.ne'
    exact hsum.sqrt hne
  have hcos' : Real.cos (Real.sqrt (x + τ x)) ≠ 0 := by rwa [hτx]
  have htan : HasDerivAt (fun y : ℝ => Real.tan (Real.sqrt (y + τ y)))
      ((1 / (Real.cos (Real.sqrt (x + τ x))) ^ 2) *
        ((1 + t') / (2 * Real.sqrt (x + τ x)))) x := by
    have h := (Real.hasDerivAt_tan hcos').comp x hsqrt
    exact h
  have hprod : HasDerivAt (fun y : ℝ => τ y * Real.tan (Real.sqrt (y + τ y)))
      (t' * Real.tan (Real.sqrt (x + τ x)) +
        τ x * ((1 / (Real.cos (Real.sqrt (x + τ x))) ^ 2) *
          ((1 + t') / (2 * Real.sqrt (x + τ x))))) x :=
    hτ.fun_mul htan
  unfold f7 D7comp
  rw [hτx] at hprod
  exact hprod

private lemma continuousAt_f7_second {x t : ℝ}
    (hcos : Real.cos (Real.sqrt (x + t)) ≠ 0) :
    ContinuousAt (fun z : ℝ => f7 x z) t := by
  have hsqrt : ContinuousAt (fun z : ℝ => Real.sqrt (x + z)) t :=
    (Real.continuous_sqrt.continuousAt (x := x + t)).comp
      ((continuous_const.add continuous_id).continuousAt (x := t))
  have htan : ContinuousAt (fun z : ℝ => Real.tan (Real.sqrt (x + z))) t := by
    have h := ContinuousAt.comp (g := Real.tan) (f := fun z : ℝ => Real.sqrt (x + z))
      (x := t) (Real.continuousAt_tan.mpr hcos) hsqrt
    simpa only [Function.comp_def] using h
  have h := continuousAt_id.mul htan
  have hfun : (id : ℝ → ℝ) * (fun z : ℝ => Real.tan (Real.sqrt (x + z))) =
      fun z : ℝ => z * Real.tan (Real.sqrt (x + z)) := by
    funext z
    rfl
  rw [hfun] at h
  change ContinuousAt (fun z : ℝ => f7 x z) t
  exact h

private lemma continuousOn_f7_comp {S : Set (ℝ × ℝ)}
    {τ : ℝ → ℝ → ℝ}
    (hτ_cont : ContinuousOn (fun p : ℝ × ℝ => τ p.1 p.2) S)
    (hgood : ∀ p ∈ S,
      0 < p.1 + τ p.1 p.2 ∧
        Real.cos (Real.sqrt (p.1 + τ p.1 p.2)) ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => f7 p.1 (τ p.1 p.2)) S := by
  intro p hp
  obtain ⟨hpos, hcos⟩ := hgood p hp
  have hx : ContinuousWithinAt (fun q : ℝ × ℝ => q.1) S p :=
    continuous_fst.continuousWithinAt
  have hτ : ContinuousWithinAt (fun q : ℝ × ℝ => τ q.1 q.2) S p :=
    hτ_cont p hp
  have hsum : ContinuousWithinAt (fun q : ℝ × ℝ => q.1 + τ q.1 q.2) S p :=
    hx.add hτ
  have hsqrt : ContinuousWithinAt
      (fun q : ℝ × ℝ => Real.sqrt (q.1 + τ q.1 q.2)) S p :=
    (Real.continuous_sqrt.continuousAt).comp_continuousWithinAt hsum
  have htan := ContinuousAt.comp_continuousWithinAt
    (g := Real.tan) (f := fun q : ℝ × ℝ => Real.sqrt (q.1 + τ q.1 q.2)) (x := p)
    (Real.continuousAt_tan.mpr hcos) hsqrt
  have htan' : ContinuousWithinAt
      (fun q : ℝ × ℝ => Real.tan (Real.sqrt (q.1 + τ q.1 q.2))) S p := by
    simpa only [Function.comp_def] using htan
  have hprod : ContinuousWithinAt
      (fun q : ℝ × ℝ => τ q.1 q.2 * Real.tan (Real.sqrt (q.1 + τ q.1 q.2))) S p :=
    hτ.mul htan'
  simpa only [f7, Pi.mul_apply] using hprod

private lemma continuousOn_f7_uncurry {S : Set (ℝ × ℝ)}
    (hgood : ∀ p ∈ S, 0 < p.1 + p.2 ∧
      Real.cos (Real.sqrt (p.1 + p.2)) ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => f7 p.1 p.2) S := by
  have h := continuousOn_f7_comp (S := S) (τ := fun _ t => t)
    continuous_snd.continuousOn (by simpa using hgood)
  simpa using h

private lemma continuousOn_D7x_of_good {S : Set (ℝ × ℝ)}
    (hgood : ∀ p ∈ S, 0 < p.1 + p.2 ∧
      Real.cos (Real.sqrt (p.1 + p.2)) ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => D7x p.1 p.2) S := by
  intro p hp
  obtain ⟨hpos, hcos⟩ := hgood p hp
  have hsum : ContinuousWithinAt (fun q : ℝ × ℝ => q.1 + q.2) S p :=
    (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1)).continuousWithinAt.add
      (continuous_snd : Continuous (fun q : ℝ × ℝ => q.2)).continuousWithinAt
  have hsqrt := (Real.continuous_sqrt.continuousAt).comp_continuousWithinAt hsum
  have hcosv := (Real.continuous_cos.continuousAt).comp_continuousWithinAt hsqrt
  have hcos2 := hcosv.pow 2
  have hnum : ContinuousWithinAt (fun q : ℝ × ℝ => q.2) S p :=
    continuous_snd.continuousWithinAt
  have hden := ((continuousWithinAt_const (b := (2 : ℝ))).mul hsqrt).mul hcos2
  have hden_ne : 2 * Real.sqrt (p.1 + p.2) *
      (Real.cos (Real.sqrt (p.1 + p.2))) ^ 2 ≠ 0 := by
    have hsp : 0 < Real.sqrt (p.1 + p.2) := Real.sqrt_pos.mpr hpos
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsp.ne') (pow_ne_zero 2 hcos)
  have hdiv := hnum.div hden hden_ne
  unfold D7x
  exact hdiv

private lemma continuousOn_D7comp_of_good {S : Set (ℝ × ℝ)}
    {τ τ' : ℝ → ℝ → ℝ}
    (hτ : ContinuousOn (fun p : ℝ × ℝ => τ p.1 p.2) S)
    (hτ' : ContinuousOn (fun p : ℝ × ℝ => τ' p.1 p.2) S)
    (hgood : ∀ p ∈ S,
      0 < p.1 + τ p.1 p.2 ∧
        Real.cos (Real.sqrt (p.1 + τ p.1 p.2)) ≠ 0) :
    ContinuousOn
      (fun p : ℝ × ℝ => D7comp p.1 (τ p.1 p.2) (τ' p.1 p.2)) S := by
  intro p hp
  obtain ⟨hpos, hcos⟩ := hgood p hp
  have hspos : 0 < Real.sqrt (p.1 + τ p.1 p.2) := Real.sqrt_pos.mpr hpos
  have hx : ContinuousWithinAt (fun q : ℝ × ℝ => q.1) S p :=
    continuous_fst.continuousWithinAt
  have hτp := hτ p hp
  have hτp' := hτ' p hp
  have hsum := hx.add hτp
  have hsqrt := (Real.continuous_sqrt.continuousAt).comp_continuousWithinAt hsum
  have htan0 := ContinuousAt.comp_continuousWithinAt
    (g := Real.tan) (f := fun q : ℝ × ℝ => Real.sqrt (q.1 + τ q.1 q.2)) (x := p)
    (Real.continuousAt_tan.mpr hcos) hsqrt
  have htan : ContinuousWithinAt
      (fun q : ℝ × ℝ => Real.tan (Real.sqrt (q.1 + τ q.1 q.2))) S p := by
    simpa only [Function.comp_def] using htan0
  have hcos0 := ContinuousAt.comp_continuousWithinAt
    (g := Real.cos) (f := fun q : ℝ × ℝ => Real.sqrt (q.1 + τ q.1 q.2)) (x := p)
    (Real.continuous_cos.continuousAt) hsqrt
  have hcosv : ContinuousWithinAt
      (fun q : ℝ × ℝ => Real.cos (Real.sqrt (q.1 + τ q.1 q.2))) S p := by
    simpa only [Function.comp_def] using hcos0
  have hcos2 := hcosv.pow 2
  have hinvcos := (continuousWithinAt_const (b := (1 : ℝ))).div hcos2
    (pow_ne_zero 2 hcos)
  have hnum := (continuousWithinAt_const (b := (1 : ℝ))).add hτp'
  have hden := (continuousWithinAt_const (b := (2 : ℝ))).mul hsqrt
  have hquot := hnum.div hden (mul_ne_zero two_ne_zero hspos.ne')
  have hinner := hinvcos.mul hquot
  have hsecond := hτp.mul hinner
  have hfirst := hτp'.mul htan
  have h := hfirst.add hsecond
  unfold D7comp
  exact h

private noncomputable def tAfun (a0 x u : ℝ) : ℝ :=
  a0 + (x ^ 2 + 1 - a0) * u

private noncomputable def tBfun (b0 x u : ℝ) : ℝ :=
  b0 + (2 * x ^ 2 + 3 - b0) * u

private noncomputable def DA7 (a0 x u : ℝ) : ℝ :=
  D7comp x (tAfun a0 x u) (2 * x * u)

private noncomputable def DB7 (b0 x u : ℝ) : ℝ :=
  D7comp x (tBfun b0 x u) (4 * x * u)

private lemma hasDerivAt_tAfun (a0 x u : ℝ) :
    HasDerivAt (fun y : ℝ => tAfun a0 y u) (2 * x * u) x := by
  unfold tAfun
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    simpa using hpow.add_const 1
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 + 1 - a0) (2 * x) x := by
    simpa using h1.sub_const a0
  have h3 := h2.mul_const u
  have h4 := h3.const_add a0
  simpa [mul_assoc] using h4

private lemma hasDerivAt_tBfun (b0 x u : ℝ) :
    HasDerivAt (fun y : ℝ => tBfun b0 y u) (4 * x * u) x := by
  unfold tBfun
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 3) (2 * (2 * x)) x := by
    have ha := hpow.const_mul 2
    have hb := ha.add_const 3
    simpa [mul_assoc] using hb
  have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 3 - b0) (2 * (2 * x)) x := by
    simpa using h1.sub_const b0
  have h3 := h2.mul_const u
  have h4 := h3.const_add b0
  have hd : (2 * (2 * x)) * u = 4 * x * u := by ring
  rw [hd] at h4
  simpa using h4

private lemma hasDerivAt_f7_tA (a0 x u : ℝ)
    (hgood : 0 < x + tAfun a0 x u ∧
      Real.cos (Real.sqrt (x + tAfun a0 x u)) ≠ 0) :
    HasDerivAt (fun y : ℝ => f7 y (tAfun a0 y u)) (DA7 a0 x u) x := by
  have h := hasDerivAt_f7_comp hgood.1 hgood.2 (hasDerivAt_tAfun a0 x u) rfl
  simpa [DA7] using h

private lemma hasDerivAt_f7_tB (b0 x u : ℝ)
    (hgood : 0 < x + tBfun b0 x u ∧
      Real.cos (Real.sqrt (x + tBfun b0 x u)) ≠ 0) :
    HasDerivAt (fun y : ℝ => f7 y (tBfun b0 y u)) (DB7 b0 x u) x := by
  have h := hasDerivAt_f7_comp hgood.1 hgood.2 (hasDerivAt_tBfun b0 x u) rfl
  simpa [DB7] using h

private lemma hasDerivAt_integral_local {F F' : ℝ → ℝ → ℝ} {x0 c d : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 x0) (hscompact : IsCompact s)
    (hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (s ×ˢ Set.uIcc c d))
    (hF'cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (s ×ˢ Set.uIcc c d))
    (hdiff : ∀ x ∈ s, ∀ t ∈ Set.uIcc c d,
      HasDerivAt (fun y : ℝ => F y t) (F' x t) x) :
    HasDerivAt (fun x : ℝ => ∫ t in c..d, F x t) (∫ t in c..d, F' x0 t) x0 := by
  have hx0s : x0 ∈ s := mem_of_mem_nhds hs
  have hprodcompact : IsCompact (s ×ˢ Set.uIcc c d) :=
    hscompact.prod isCompact_uIcc
  have hnonempty : (s ×ˢ Set.uIcc c d).Nonempty :=
    ⟨(x0, c), hx0s, Set.left_mem_uIcc⟩
  obtain ⟨pM, hpM_mem, hpM_max⟩ :=
    hprodcompact.exists_isMaxOn hnonempty hF'cont.abs
  let M : ℝ := |F' pM.1 pM.2|
  have hM : ∀ p ∈ s ×ˢ Set.uIcc c d, ‖F' p.1 p.2‖ ≤ M := by
    intro p hp
    rw [Real.norm_eq_abs]
    exact hpM_max hp
  have hF_section : ∀ x ∈ s, ContinuousOn (fun t : ℝ => F x t) (Set.uIcc c d) := by
    intro x hx
    have hmap : ContinuousOn (fun t : ℝ => (x, t)) (Set.uIcc c d) := by
      exact (continuous_const.prodMk continuous_id).continuousOn
    exact hFcont.comp hmap (fun t ht => ⟨hx, ht⟩)
  have hF'_section : ∀ x ∈ s, ContinuousOn (fun t : ℝ => F' x t) (Set.uIcc c d) := by
    intro x hx
    have hmap : ContinuousOn (fun t : ℝ => (x, t)) (Set.uIcc c d) := by
      exact (continuous_const.prodMk continuous_id).continuousOn
    exact hF'cont.comp hmap (fun t ht => ⟨hx, ht⟩)
  have hF_meas : ∀ᶠ x in 𝓝 x0,
      AEStronglyMeasurable (fun t : ℝ => F x t) (volume.restrict (Ι c d)) := by
    filter_upwards [hs] with x hx
    have hcont := (hF_section x hx).mono Set.uIoc_subset_uIcc
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun t : ℝ => F x0 t) volume c d :=
    (hF_section x0 hx0s).intervalIntegrable (μ := volume)
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ => F' x0 t)
      (volume.restrict (Ι c d)) := by
    have hcont := (hF'_section x0 hx0s).mono Set.uIoc_subset_uIcc
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι c d → ∀ x ∈ s, ‖F' x t‖ ≤ M := by
    filter_upwards with t ht x hx
    exact hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ => M) volume c d :=
    intervalIntegrable_const
  have hdiff_ae : ∀ᵐ t ∂volume, t ∈ Ι c d → ∀ x ∈ s,
      HasDerivAt (fun y : ℝ => F y t) (F' x t) x := by
    filter_upwards with t ht x hx
    exact hdiff x hx t (Set.uIoc_subset_uIcc ht)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := x0) (s := s) (a := c) (b := d)
    (μ := volume) (bound := fun _ : ℝ => M)
    hs hF_meas hF_int hF'_meas h_bound hbound_int hdiff_ae
  exact h.2

private lemma lower_change (a0 y : ℝ) (F : ℝ → ℝ) :
    (y ^ 2 + 1 - a0) *
        (∫ u in (0 : ℝ)..1, F (a0 + (y ^ 2 + 1 - a0) * u)) =
      ∫ t in a0..(y ^ 2 + 1), F t := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := y ^ 2 + 1 - a0) (d := a0) (f := F)
  have hleft : a0 + (y ^ 2 + 1 - a0) * 0 = a0 := by ring
  have hright : a0 + (y ^ 2 + 1 - a0) * 1 = y ^ 2 + 1 := by ring
  rw [hleft, hright, smul_eq_mul] at h
  exact h

private lemma upper_change (b0 y : ℝ) (F : ℝ → ℝ) :
    (2 * y ^ 2 + 3 - b0) *
        (∫ u in (0 : ℝ)..1, F (b0 + (2 * y ^ 2 + 3 - b0) * u)) =
      ∫ t in b0..(2 * y ^ 2 + 3), F t := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := 2 * y ^ 2 + 3 - b0) (d := b0) (f := F)
  have hleft : b0 + (2 * y ^ 2 + 3 - b0) * 0 = b0 := by ring
  have hright : b0 + (2 * y ^ 2 + 3 - b0) * 1 = 2 * y ^ 2 + 3 := by ring
  rw [hleft, hright, smul_eq_mul] at h
  exact h

theorem p7 : p7_stmt := by
  unfold p7_stmt
  intro x hgood
  let a0 : ℝ := x ^ 2 + 1
  let b0 : ℝ := 2 * x ^ 2 + 3
  have hgood' : ∀ t ∈ Set.Icc a0 b0,
      0 < x + t ∧ Real.cos (Real.sqrt (x + t)) ≠ 0 := by
    simpa [a0, b0] using hgood
  have hdiff_pos : 0 < b0 - a0 := by
    dsimp [a0, b0]
    nlinarith [sq_nonneg x]
  have hab_le : a0 ≤ b0 := by linarith
  let U : Set (ℝ × ℝ) :=
    {p | 0 < p.1 + p.2 ∧ Real.cos (Real.sqrt (p.1 + p.2)) ≠ 0}
  have hUopen : IsOpen U := by
    dsimp only [U]
    have hfst : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
    have hsnd : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
    have hsum : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := hfst.add hsnd
    have hsqrtc : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 + p.2)) :=
      Real.continuous_sqrt.comp hsum
    have hcosc : Continuous (fun p : ℝ × ℝ => Real.cos (Real.sqrt (p.1 + p.2))) :=
      Real.continuous_cos.comp hsqrtc
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1 + p.2} :=
      isOpen_Ioi.preimage hsum
    have h2 : IsOpen {p : ℝ × ℝ | Real.cos (Real.sqrt (p.1 + p.2)) ≠ 0} :=
      isOpen_ne.preimage hcosc
    exact h1.inter h2
  have hsub0 : ({x} ×ˢ Set.uIcc a0 b0) ⊆ U := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    have hp1eq : p.1 = x := by simpa using hp1
    have htIcc : p.2 ∈ Set.Icc a0 b0 := by
      have h := hp2
      rwa [Set.uIcc_of_le hab_le] at h
    have hg := hgood' p.2 htIcc
    dsimp only [U]
    simp only [Set.mem_ofPred_eq]
    rw [hp1eq]
    exact hg
  obtain ⟨u₀, v₀, hu₀open, hv₀open, hxu₀, htv₀, huv⟩ :=
    generalized_tube_lemma (s := ({x} : Set ℝ)) (t := Set.uIcc a0 b0)
      (n := U) isCompact_singleton isCompact_uIcc hUopen hsub0
  have ha0_in_v : a0 ∈ v₀ := htv₀ Set.left_mem_uIcc
  have hb0_in_v : b0 ∈ v₀ := htv₀ Set.right_mem_uIcc
  obtain ⟨εA, hεApos, hballA⟩ := Metric.mem_nhds_iff.mp (hv₀open.mem_nhds ha0_in_v)
  obtain ⟨εB, hεBpos, hballB⟩ := Metric.mem_nhds_iff.mp (hv₀open.mem_nhds hb0_in_v)
  let u : Set ℝ :=
    (u₀ ∩ ((fun y : ℝ => y ^ 2 + 1) ⁻¹' Metric.ball a0 εA)) ∩
      ((fun y : ℝ => 2 * y ^ 2 + 3) ⁻¹' Metric.ball b0 εB)
  have hu_open : IsOpen u := by
    dsimp only [u]
    have hcontA : Continuous (fun y : ℝ => y ^ 2 + 1) := by fun_prop
    have hcontB : Continuous (fun y : ℝ => 2 * y ^ 2 + 3) := by fun_prop
    exact (hu₀open.inter (Metric.isOpen_ball.preimage hcontA)).inter
      (Metric.isOpen_ball.preimage hcontB)
  have hx_u₀ : x ∈ u₀ := hxu₀ rfl
  have hxa_ball : (x ^ 2 + 1) ∈ Metric.ball a0 εA := by
    simpa [a0] using Metric.mem_ball_self (x := a0) (ε := εA) hεApos
  have hxb_ball : (2 * x ^ 2 + 3) ∈ Metric.ball b0 εB := by
    simpa [b0] using Metric.mem_ball_self (x := b0) (ε := εB) hεBpos
  have hx_u : x ∈ u := by
    dsimp only [u]
    exact ⟨⟨hx_u₀, hxa_ball⟩, hxb_ball⟩
  obtain ⟨η, hηpos, hballu⟩ := Metric.mem_nhds_iff.mp (hu_open.mem_nhds hx_u)
  let δ : ℝ := η / 2
  let s : Set ℝ := Set.Icc (x - δ) (x + δ)
  have hs_nhds : s ∈ 𝓝 x := by
    have hIoo : Set.Ioo (x - δ) (x + δ) ∈ 𝓝 x :=
      Ioo_mem_nhds (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
    exact mem_of_superset hIoo (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  have hs_compact : IsCompact s := isCompact_Icc
  have hs_subset_u : s ⊆ u := by
    intro y hy
    apply hballu
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : |y - x| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    dsimp [δ] at hle
    linarith
  have mem_u0_of_s : ∀ y ∈ s, y ∈ u₀ := by
    intro y hy
    exact (hs_subset_u hy).1.1
  have mem_aball_of_s : ∀ y ∈ s, y ^ 2 + 1 ∈ Metric.ball a0 εA := by
    intro y hy
    exact (hs_subset_u hy).1.2
  have mem_bball_of_s : ∀ y ∈ s, 2 * y ^ 2 + 3 ∈ Metric.ball b0 εB := by
    intro y hy
    exact (hs_subset_u hy).2
  have hGoodA : ∀ p ∈ s ×ˢ Set.uIcc a0 b0,
      0 < p.1 + p.2 ∧ Real.cos (Real.sqrt (p.1 + p.2)) ≠ 0 := by
    intro p hp
    have hyu0 := mem_u0_of_s p.1 hp.1
    have htv : p.2 ∈ v₀ := htv₀ hp.2
    have hU : p ∈ U := huv ⟨hyu0, htv⟩
    simpa [U] using hU
  have hGoodJA : ∀ p ∈ s ×ˢ Set.uIcc (0 : ℝ) 1,
      0 < p.1 + tAfun a0 p.1 p.2 ∧
        Real.cos (Real.sqrt (p.1 + tAfun a0 p.1 p.2)) ≠ 0 := by
    intro p hp
    rcases hp with ⟨hy_s, hu_i⟩
    have hy_u0 := mem_u0_of_s p.1 hy_s
    have hmem_ball := mem_aball_of_s p.1 hy_s
    have hu_Icc : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
      have h := hu_i
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    have hdist : |p.1 ^ 2 + 1 - a0| < εA := by
      have h := Metric.mem_ball.mp hmem_ball
      rwa [Real.dist_eq] at h
    have ht_ball : tAfun a0 p.1 p.2 ∈ Metric.ball a0 εA := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hnonneg : 0 ≤ |p.1 ^ 2 + 1 - a0| := abs_nonneg _
      have hprod : |p.1 ^ 2 + 1 - a0| * p.2 < εA := by
        calc |p.1 ^ 2 + 1 - a0| * p.2
            ≤ |p.1 ^ 2 + 1 - a0| * 1 :=
              mul_le_mul_of_nonneg_left hu_Icc.2 hnonneg
          _ = |p.1 ^ 2 + 1 - a0| := mul_one _
          _ < εA := hdist
      have ht_eq : tAfun a0 p.1 p.2 - a0 = (p.1 ^ 2 + 1 - a0) * p.2 := by
        unfold tAfun
        ring
      rw [ht_eq, abs_mul, abs_of_nonneg hu_Icc.1]
      exact hprod
    have ht_v : tAfun a0 p.1 p.2 ∈ v₀ := hballA ht_ball
    have hU : (p.1, tAfun a0 p.1 p.2) ∈ U := huv ⟨hy_u0, ht_v⟩
    simpa [U] using hU
  have hGoodJB : ∀ p ∈ s ×ˢ Set.uIcc (0 : ℝ) 1,
      0 < p.1 + tBfun b0 p.1 p.2 ∧
        Real.cos (Real.sqrt (p.1 + tBfun b0 p.1 p.2)) ≠ 0 := by
    intro p hp
    rcases hp with ⟨hy_s, hu_i⟩
    have hy_u0 := mem_u0_of_s p.1 hy_s
    have hmem_ball := mem_bball_of_s p.1 hy_s
    have hu_Icc : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
      have h := hu_i
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    have hdist : |2 * p.1 ^ 2 + 3 - b0| < εB := by
      have h := Metric.mem_ball.mp hmem_ball
      rwa [Real.dist_eq] at h
    have ht_ball : tBfun b0 p.1 p.2 ∈ Metric.ball b0 εB := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hnonneg : 0 ≤ |2 * p.1 ^ 2 + 3 - b0| := abs_nonneg _
      have hprod : |2 * p.1 ^ 2 + 3 - b0| * p.2 < εB := by
        calc |2 * p.1 ^ 2 + 3 - b0| * p.2
            ≤ |2 * p.1 ^ 2 + 3 - b0| * 1 :=
              mul_le_mul_of_nonneg_left hu_Icc.2 hnonneg
          _ = |2 * p.1 ^ 2 + 3 - b0| := mul_one _
          _ < εB := hdist
      have ht_eq : tBfun b0 p.1 p.2 - b0 = (2 * p.1 ^ 2 + 3 - b0) * p.2 := by
        unfold tBfun
        ring
      rw [ht_eq, abs_mul, abs_of_nonneg hu_Icc.1]
      exact hprod
    have ht_v : tBfun b0 p.1 p.2 ∈ v₀ := hballB ht_ball
    have hU : (p.1, tBfun b0 p.1 p.2) ∈ U := huv ⟨hy_u0, ht_v⟩
    simpa [U] using hU
  have hFA_cont : ContinuousOn (fun p : ℝ × ℝ => f7 p.1 p.2)
      (s ×ˢ Set.uIcc a0 b0) := continuousOn_f7_uncurry hGoodA
  have hFA'_cont : ContinuousOn (fun p : ℝ × ℝ => D7x p.1 p.2)
      (s ×ˢ Set.uIcc a0 b0) := continuousOn_D7x_of_good hGoodA
  have hdiffA : ∀ y ∈ s, ∀ t ∈ Set.uIcc a0 b0,
      HasDerivAt (fun z : ℝ => f7 z t) (D7x y t) y := by
    intro y hy t ht
    have hg := hGoodA (y, t) ⟨hy, ht⟩
    exact hasDerivAt_f7_x hg.1 hg.2
  have hderivA := hasDerivAt_integral_local
    (F := fun y t => f7 y t) (F' := fun y t => D7x y t)
    (x0 := x) (c := a0) (d := b0) (s := s)
    hs_nhds hs_compact hFA_cont hFA'_cont hdiffA
  have hτA_cont : ContinuousOn (fun p : ℝ × ℝ => tAfun a0 p.1 p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    unfold tAfun
    fun_prop
  have hτA'_cont : ContinuousOn (fun p : ℝ × ℝ => 2 * p.1 * p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hFJA_cont : ContinuousOn
      (fun p : ℝ × ℝ => f7 p.1 (tAfun a0 p.1 p.2))
      (s ×ˢ Set.uIcc (0 : ℝ) 1) :=
    continuousOn_f7_comp hτA_cont hGoodJA
  have hFJA'_cont : ContinuousOn (fun p : ℝ × ℝ => DA7 a0 p.1 p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have h := continuousOn_D7comp_of_good (S := s ×ˢ Set.uIcc (0 : ℝ) 1)
      (τ := fun y u => tAfun a0 y u) (τ' := fun y u => 2 * y * u)
      hτA_cont hτA'_cont hGoodJA
    simpa only [DA7] using h
  have hdiffJA : ∀ y ∈ s, ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => f7 z (tAfun a0 z u)) (DA7 a0 y u) y := by
    intro y hy u hu
    have hg := hGoodJA (y, u) ⟨hy, hu⟩
    exact hasDerivAt_f7_tA a0 y u hg
  have hderivJA := hasDerivAt_integral_local
    (F := fun y u => f7 y (tAfun a0 y u))
    (F' := fun y u => DA7 a0 y u)
    (x0 := x) (c := (0 : ℝ)) (d := (1 : ℝ)) (s := s)
    hs_nhds hs_compact hFJA_cont hFJA'_cont hdiffJA
  have hτB_cont : ContinuousOn (fun p : ℝ × ℝ => tBfun b0 p.1 p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    unfold tBfun
    fun_prop
  have hτB'_cont : ContinuousOn (fun p : ℝ × ℝ => 4 * p.1 * p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hFJB_cont : ContinuousOn
      (fun p : ℝ × ℝ => f7 p.1 (tBfun b0 p.1 p.2))
      (s ×ˢ Set.uIcc (0 : ℝ) 1) :=
    continuousOn_f7_comp hτB_cont hGoodJB
  have hFJB'_cont : ContinuousOn (fun p : ℝ × ℝ => DB7 b0 p.1 p.2)
      (s ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have h := continuousOn_D7comp_of_good (S := s ×ˢ Set.uIcc (0 : ℝ) 1)
      (τ := fun y u => tBfun b0 y u) (τ' := fun y u => 4 * y * u)
      hτB_cont hτB'_cont hGoodJB
    simpa only [DB7] using h
  have hdiffJB : ∀ y ∈ s, ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => f7 z (tBfun b0 z u)) (DB7 b0 y u) y := by
    intro y hy u hu
    have hg := hGoodJB (y, u) ⟨hy, hu⟩
    exact hasDerivAt_f7_tB b0 y u hg
  have hderivJB := hasDerivAt_integral_local
    (F := fun y u => f7 y (tBfun b0 y u))
    (F' := fun y u => DB7 b0 y u)
    (x0 := x) (c := (0 : ℝ)) (d := (1 : ℝ)) (s := s)
    hs_nhds hs_compact hFJB_cont hFJB'_cont hdiffJB
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hcA : HasDerivAt (fun y : ℝ => y ^ 2 + 1 - a0) (2 * x) x := by
    simpa using (hpow.add_const 1).sub_const a0
  have hcB : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 3 - b0) (4 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * x)) x := by
      simpa [mul_assoc] using hpow.const_mul 2
    have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 3) (2 * (2 * x)) x := by
      simpa [mul_assoc] using h1.add_const 3
    have h3 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 3 - b0) (2 * (2 * x)) x := by
      simpa using h2.sub_const b0
    have hd : 2 * (2 * x) = 4 * x := by ring
    rwa [hd] at h3
  have hJA_x : (∫ u in (0 : ℝ)..1, f7 x (tAfun a0 x u)) = f7 x a0 := by
    have hfun : (fun u : ℝ => f7 x (tAfun a0 x u)) = fun _ : ℝ => f7 x a0 := by
      funext u
      have ht : tAfun a0 x u = a0 := by
        unfold tAfun
        dsimp [a0]
        ring
      rw [ht]
    rw [hfun]
    simp
  have hJB_x : (∫ u in (0 : ℝ)..1, f7 x (tBfun b0 x u)) = f7 x b0 := by
    have hfun : (fun u : ℝ => f7 x (tBfun b0 x u)) = fun _ : ℝ => f7 x b0 := by
      funext u
      have ht : tBfun b0 x u = b0 := by
        unfold tBfun
        dsimp [b0]
        ring
      rw [ht]
    rw [hfun]
    simp
  have htermB : HasDerivAt
      (fun y : ℝ => -((y ^ 2 + 1 - a0) *
        (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u))))
      (-(2 * x * f7 x a0)) x := by
    have hneg := (hcA.fun_mul hderivJA).neg
    have hc0 : x ^ 2 + 1 - a0 = 0 := by
      dsimp [a0]
      ring
    convert hneg using 1
    rw [hJA_x, hc0]
    ring
  have htermC : HasDerivAt
      (fun y : ℝ => (2 * y ^ 2 + 3 - b0) *
        (∫ u in (0 : ℝ)..1, f7 y (tBfun b0 y u)))
      (4 * x * f7 x b0) x := by
    have hprod := hcB.fun_mul hderivJB
    have hc0 : 2 * x ^ 2 + 3 - b0 = 0 := by
      dsimp [b0]
      ring
    convert hprod using 1
    rw [hJB_x, hc0]
    ring
  have hfA_val : f7 x a0 = (x ^ 2 + 1) * Real.tan (Real.sqrt (x ^ 2 + 1 + x)) := by
    unfold f7
    have harg : x + a0 = x ^ 2 + 1 + x := by dsimp [a0]; ring
    rw [harg]
  have hfB_val : f7 x b0 =
      (2 * x ^ 2 + 3) * Real.tan (Real.sqrt (2 * x ^ 2 + 3 + x)) := by
    unfold f7
    have harg : x + b0 = 2 * x ^ 2 + 3 + x := by dsimp [b0]; ring
    rw [harg]
  have hAB := hderivA.fun_add htermB
  have hGraw := hAB.fun_add htermC
  have hG : HasDerivAt
      (fun y : ℝ => ((∫ t in a0..b0, f7 y t) +
        (-((y ^ 2 + 1 - a0) *
          (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u))))) +
        ((2 * y ^ 2 + 3 - b0) *
          (∫ u in (0 : ℝ)..1, f7 y (tBfun b0 y u))))
      (4 * x * (2 * x ^ 2 + 3) * Real.tan (Real.sqrt (2 * x ^ 2 + 3 + x)) -
        2 * x * (x ^ 2 + 1) * Real.tan (Real.sqrt (x ^ 2 + 1 + x)) +
        ∫ t in (x ^ 2 + 1)..(2 * x ^ 2 + 3),
          t / (2 * Real.sqrt (x + t) * (Real.cos (Real.sqrt (x + t))) ^ 2)) x := by
    refine hGraw.congr_deriv ?_
    rw [hfA_val, hfB_val]
    dsimp [a0, b0, D7x]
    ring
  have hy7_eq : (fun y : ℝ => y7 y) =ᶠ[𝓝 x]
      (fun y : ℝ => ((∫ t in a0..b0, f7 y t) +
        (-((y ^ 2 + 1 - a0) *
          (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u))))) +
        ((2 * y ^ 2 + 3 - b0) *
          (∫ u in (0 : ℝ)..1, f7 y (tBfun b0 y u)))) := by
    filter_upwards [hs_nhds] with y hy
    have hy_u0 : y ∈ u₀ := mem_u0_of_s y hy
    have hcont_y_v : ContinuousOn (fun t : ℝ => f7 y t) v₀ := by
      intro t ht
      have hU : (y, t) ∈ U := huv ⟨hy_u0, ht⟩
      have hg : 0 < y + t ∧ Real.cos (Real.sqrt (y + t)) ≠ 0 := by
        simpa [U] using hU
      exact (continuousAt_f7_second hg.2).continuousWithinAt
    have hay_ball := mem_aball_of_s y hy
    have hby_ball := mem_bball_of_s y hy
    have hsubA_v : Set.uIcc (y ^ 2 + 1) a0 ⊆ v₀ := by
      have hconv : segment ℝ (y ^ 2 + 1) a0 ⊆ Metric.ball a0 εA := by
        apply (convex_ball a0 εA).segment_subset
        · exact hay_ball
        · exact Metric.mem_ball_self (x := a0) (ε := εA) hεApos
      have hseg : segment ℝ (y ^ 2 + 1) a0 = Set.uIcc (y ^ 2 + 1) a0 :=
        segment_eq_uIcc (y ^ 2 + 1) a0
      rw [hseg] at hconv
      exact hconv.trans hballA
    have hsubB_v : Set.uIcc b0 (2 * y ^ 2 + 3) ⊆ v₀ := by
      have hconv : segment ℝ b0 (2 * y ^ 2 + 3) ⊆ Metric.ball b0 εB := by
        apply (convex_ball b0 εB).segment_subset
        · exact Metric.mem_ball_self (x := b0) (ε := εB) hεBpos
        · exact hby_ball
      have hseg : segment ℝ b0 (2 * y ^ 2 + 3) = Set.uIcc b0 (2 * y ^ 2 + 3) :=
        segment_eq_uIcc b0 (2 * y ^ 2 + 3)
      rw [hseg] at hconv
      exact hconv.trans hballB
    have hInt1 : IntervalIntegrable (fun t : ℝ => f7 y t) volume (y ^ 2 + 1) a0 :=
      (hcont_y_v.mono hsubA_v).intervalIntegrable (μ := volume)
    have hInt2 : IntervalIntegrable (fun t : ℝ => f7 y t) volume a0 b0 :=
      (hcont_y_v.mono htv₀).intervalIntegrable (μ := volume)
    have hInt3 : IntervalIntegrable (fun t : ℝ => f7 y t) volume b0 (2 * y ^ 2 + 3) :=
      (hcont_y_v.mono hsubB_v).intervalIntegrable (μ := volume)
    have hInt12 : IntervalIntegrable (fun t : ℝ => f7 y t) volume (y ^ 2 + 1) b0 :=
      hInt1.trans hInt2
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hInt12 hInt3
    have hsplit : (∫ t in (y ^ 2 + 1)..(2 * y ^ 2 + 3), f7 y t) =
        (∫ t in (y ^ 2 + 1)..a0, f7 y t) +
          (∫ t in a0..b0, f7 y t) +
          (∫ t in b0..(2 * y ^ 2 + 3), f7 y t) := by
      rw [← hsplit2, ← hsplit1]
    have hAchange := lower_change a0 y (fun t : ℝ => f7 y t)
    have hAchange' : (y ^ 2 + 1 - a0) *
        (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u)) =
          ∫ t in a0..(y ^ 2 + 1), f7 y t := hAchange
    have hlow : (∫ t in (y ^ 2 + 1)..a0, f7 y t) =
        -((y ^ 2 + 1 - a0) *
          (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u))) := by
      rw [intervalIntegral.integral_symm (a := a0) (b := y ^ 2 + 1)]
      rw [← hAchange']
    have hBchange := upper_change b0 y (fun t : ℝ => f7 y t)
    have hBchange' : (2 * y ^ 2 + 3 - b0) *
        (∫ u in (0 : ℝ)..1, f7 y (tBfun b0 y u)) =
          ∫ t in b0..(2 * y ^ 2 + 3), f7 y t := hBchange
    calc y7 y = ∫ t in (y ^ 2 + 1)..(2 * y ^ 2 + 3), f7 y t := rfl
      _ = (∫ t in (y ^ 2 + 1)..a0, f7 y t) +
            (∫ t in a0..b0, f7 y t) +
            (∫ t in b0..(2 * y ^ 2 + 3), f7 y t) := hsplit
      _ = ((∫ t in a0..b0, f7 y t) +
            (-((y ^ 2 + 1 - a0) *
              (∫ u in (0 : ℝ)..1, f7 y (tAfun a0 y u))))) +
            ((2 * y ^ 2 + 3 - b0) *
              (∫ u in (0 : ℝ)..1, f7 y (tBfun b0 y u))) := by
        rw [hlow, hBchange']
        ring
  exact hG.congr_of_eventuallyEq hy7_eq

end

end awesome_exams.ma117.final.y2020_fall.p7
