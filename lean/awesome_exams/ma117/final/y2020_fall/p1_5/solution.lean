module

public import awesome_exams.ma117.final.y2020_fall.p1_5.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Separation.CompletelyRegular
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p1_5

open MeasureTheory Filter
open scoped Topology

public section

private lemma arctan_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg t]
  have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 2 := by
    have h4 : 1 + t ^ 2 ≤ 4 := by nlinarith [ht0, ht1]
    have hsq := Real.sqrt_le_sqrt h4
    have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    rwa [hsq4] at hsq
  have hhalf : t / 2 ≤ t / Real.sqrt (1 + t ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) hsqrt_pos]
    exact mul_le_mul_of_nonneg_left hsqrt_le ht0
  calc t / 2 ≤ t / Real.sqrt (1 + t ^ 2) := hhalf
    _ = Real.sin (Real.arctan t) := (Real.sin_arctan t).symm
    _ ≤ Real.arctan t := Real.sin_le (Real.arctan_nonneg.mpr ht0)

private lemma continuousOn_rpow_const_real (s : Set ℝ) (p : ℝ)
    (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn (fun x : ℝ => Real.rpow x p) s := by
  intro x hx
  have h' := Real.continuousAt_rpow_const x p (Or.inl (hs x hx))
  have hfun : (fun y : ℝ => Real.rpow y p) = fun y : ℝ => y ^ p := by
    funext y
    exact Real.rpow_eq_pow y p
  rw [hfun]
  exact h'.continuousWithinAt

private lemma rpow_neg_eq_inv_real (x : ℝ) (hx : 0 ≤ x) (k : ℝ) :
    Real.rpow x (-k) = (Real.rpow x k)⁻¹ := by
  have h1 : Real.rpow x (-k) = x ^ (-k) := Real.rpow_eq_pow x (-k)
  have h2 : Real.rpow x k = x ^ k := Real.rpow_eq_pow x k
  rw [h1, h2, Real.rpow_neg hx k]

private lemma rpow_two_sub (x : ℝ) (hx : 0 < x) (k : ℝ) :
    Real.rpow x (2 - k) = x ^ 2 / Real.rpow x k := by
  have h1 : Real.rpow x (2 - k) = x ^ (2 - k) := Real.rpow_eq_pow x (2 - k)
  have h2 : Real.rpow x k = x ^ k := Real.rpow_eq_pow x k
  rw [h1, show (2 : ℝ) - k = 2 + (-k) by ring, Real.rpow_add hx, Real.rpow_two x,
    Real.rpow_neg hx.le k]
  rw [h2, div_eq_mul_inv]

private lemma mem_Ioi_one_pos {x : ℝ} (hx : x ∈ Set.Ioi (1 : ℝ)) : 0 < x := by
  have h1 : (1 : ℝ) < x := Set.mem_Ioi.mp hx
  linarith

private lemma integrableOn_iff_of_comparable {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hfcont : ContinuousOn f s) (hgcont : ContinuousOn g s)
    (hfn : ∀ x ∈ s, 0 ≤ f x) (hgn : ∀ x ∈ s, 0 ≤ g x)
    {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ s, c * f x ≤ g x) (hupp : ∀ x ∈ s, g x ≤ C * f x) :
    IntegrableOn g s volume ↔ IntegrableOn f s volume := by
  have hfmeas : AEStronglyMeasurable f (volume.restrict s) := hfcont.aestronglyMeasurable hs
  have hgmeas : AEStronglyMeasurable g (volume.restrict s) := hgcont.aestronglyMeasurable hs
  constructor
  · intro hg
    have hint : Integrable (fun x => g x / c) (volume.restrict s) := by
      have h := hg.mul_const (c⁻¹)
      simpa [div_eq_mul_inv] using h
    refine Integrable.mono' hint hfmeas ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn x hx)]
    have h1 : f x ≤ g x / c := by
      rw [le_div_iff₀ hc]
      linarith [hlow x hx]
    exact h1
  · intro hf
    have hint : Integrable (fun x => C * f x) (volume.restrict s) := hf.const_mul C
    refine Integrable.mono' hint hgmeas ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn x hx)]
    exact hupp x hx

theorem p1_5 : p1_5_stmt := by
  intro k
  have hleft : IntegrableOn (fun x : ℝ => integrand1_5 k x) (Set.Ioo (0 : ℝ) 1) ↔ k < 3 := by
    have hcont_f : ContinuousOn (fun x : ℝ => Real.rpow x (2 - k)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_rpow_const_real _ _ (fun x hx => hx.1.ne')
    have harctan_cont : ContinuousOn (fun x : ℝ => Real.arctan (x ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
      (Real.continuous_arctan.comp (continuous_id.pow 2)).continuousOn
    have hden_cont : ContinuousOn (fun x : ℝ => Real.rpow x k) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_rpow_const_real _ _ (fun x hx => hx.1.ne')
    have hcont_g : ContinuousOn (fun x : ℝ => integrand1_5 k x) (Set.Ioo (0 : ℝ) 1) := by
      have hfun : (fun x : ℝ => integrand1_5 k x) =
          fun x : ℝ => Real.arctan (x ^ 2) / Real.rpow x k := by
        funext x; rfl
      rw [hfun]
      exact harctan_cont.div hden_cont (fun x hx => (Real.rpow_pos_of_pos hx.1 k).ne')
    have hfn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Real.rpow x (2 - k) :=
      fun x hx => (Real.rpow_pos_of_pos hx.1 (2 - k)).le
    have hgn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ integrand1_5 k x := by
      intro x hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos hx.1 k
      have hnum : 0 ≤ Real.arctan (x ^ 2) := Real.arctan_nonneg.mpr (sq_nonneg x)
      exact div_nonneg hnum hden.le
    have hpow_eq : ∀ x : ℝ, 0 < x →
        Real.rpow x (2 - k) = x ^ 2 / Real.rpow x k :=
      fun x hx => rpow_two_sub x hx k
    have hlow : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * Real.rpow x (2 - k) ≤ integrand1_5 k x := by
      intro x hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos hx.1 k
      have ht0 : 0 ≤ x ^ 2 := sq_nonneg x
      have ht1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hl : x ^ 2 / 2 ≤ Real.arctan (x ^ 2) := arctan_ge_half ht0 ht1
      unfold integrand1_5
      rw [hpow_eq x hx.1]
      have heq : (1 / 2 : ℝ) * (x ^ 2 / Real.rpow x k) =
          (x ^ 2 / 2) / Real.rpow x k := by
        field_simp [hden.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hl hden.le
    have hupp : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        integrand1_5 k x ≤ (1 : ℝ) * Real.rpow x (2 - k) := by
      intro x hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos hx.1 k
      have hu : Real.arctan (x ^ 2) ≤ x ^ 2 := Real.arctan_le_self (sq_nonneg x)
      unfold integrand1_5
      rw [hpow_eq x hx.1]
      have hle : Real.arctan (x ^ 2) / Real.rpow x k ≤ x ^ 2 / Real.rpow x k :=
        div_le_div_of_nonneg_right hu hden.le
      simpa using hle
    have hcomp := integrableOn_iff_of_comparable (s := Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo hcont_f hcont_g hfn hgn (c := (1 / 2 : ℝ)) (C := (1 : ℝ))
      (by norm_num) hlow hupp
    have hpowiff : IntegrableOn (fun x : ℝ => Real.rpow x (2 - k)) (Set.Ioo (0 : ℝ) 1) ↔ k < 3 := by
      have hfun : (fun x : ℝ => Real.rpow x (2 - k)) = fun x : ℝ => x ^ (2 - k) := by
        funext x; exact Real.rpow_eq_pow x (2 - k)
      rw [hfun]
      have h := intervalIntegral.integrableOn_Ioo_rpow_iff (s := (2 - k)) (t := (1 : ℝ)) zero_lt_one
      rw [h]
      constructor <;> intro h' <;> linarith
    exact hcomp.trans hpowiff
  have hright : IntegrableOn (fun x : ℝ => integrand1_5 k x) (Set.Ioi (1 : ℝ)) ↔ 1 < k := by
    have hcont_f : ContinuousOn (fun x : ℝ => Real.rpow x (-k)) (Set.Ioi (1 : ℝ)) :=
      continuousOn_rpow_const_real _ _ (fun x hx => (mem_Ioi_one_pos hx).ne')
    have harctan_cont : ContinuousOn (fun x : ℝ => Real.arctan (x ^ 2)) (Set.Ioi (1 : ℝ)) :=
      (Real.continuous_arctan.comp (continuous_id.pow 2)).continuousOn
    have hden_cont : ContinuousOn (fun x : ℝ => Real.rpow x k) (Set.Ioi (1 : ℝ)) :=
      continuousOn_rpow_const_real _ _ (fun x hx => (mem_Ioi_one_pos hx).ne')
    have hcont_g : ContinuousOn (fun x : ℝ => integrand1_5 k x) (Set.Ioi (1 : ℝ)) := by
      have hfun : (fun x : ℝ => integrand1_5 k x) =
          fun x : ℝ => Real.arctan (x ^ 2) / Real.rpow x k := by
        funext x; rfl
      rw [hfun]
      exact harctan_cont.div hden_cont
        (fun x hx => (Real.rpow_pos_of_pos (mem_Ioi_one_pos hx) k).ne')
    have hfn : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ Real.rpow x (-k) :=
      fun x hx => (Real.rpow_pos_of_pos (mem_Ioi_one_pos hx) (-k)).le
    have hgn : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ integrand1_5 k x := by
      intro x hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos (mem_Ioi_one_pos hx) k
      have hnum : 0 ≤ Real.arctan (x ^ 2) := Real.arctan_nonneg.mpr (sq_nonneg x)
      exact div_nonneg hnum hden.le
    have hlow : ∀ x ∈ Set.Ioi (1 : ℝ),
        (Real.pi / 4) * Real.rpow x (-k) ≤ integrand1_5 k x := by
      intro x hx
      have hx0 : 0 < x := mem_Ioi_one_pos hx
      have hx1 : (1 : ℝ) < x := Set.mem_Ioi.mp hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos hx0 k
      have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith [hx1]
      have hlo : Real.pi / 4 ≤ Real.arctan (x ^ 2) := by
        have := Real.arctan_mono hx2
        simpa using this
      unfold integrand1_5
      rw [rpow_neg_eq_inv_real x hx0.le k, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hden.le)
    have hupp : ∀ x ∈ Set.Ioi (1 : ℝ),
        integrand1_5 k x ≤ (Real.pi / 2) * Real.rpow x (-k) := by
      intro x hx
      have hx0 : 0 < x := mem_Ioi_one_pos hx
      have hden : 0 < Real.rpow x k := Real.rpow_pos_of_pos hx0 k
      have hhi : Real.arctan (x ^ 2) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two (x ^ 2)).le
      unfold integrand1_5
      rw [rpow_neg_eq_inv_real x hx0.le k, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hden.le)
    have hcomp := integrableOn_iff_of_comparable (s := Set.Ioi (1 : ℝ))
      measurableSet_Ioi hcont_f hcont_g hfn hgn
      (c := Real.pi / 4) (C := Real.pi / 2)
      (by linarith [Real.pi_pos]) hlow hupp
    have hpowiff : IntegrableOn (fun x : ℝ => Real.rpow x (-k)) (Set.Ioi (1 : ℝ)) ↔ 1 < k := by
      have hfun : (fun x : ℝ => Real.rpow x (-k)) = fun x : ℝ => x ^ (-k) := by
        funext x; exact Real.rpow_eq_pow x (-k)
      rw [hfun]
      have h := integrableOn_Ioi_rpow_iff (s := (-k)) (t := (1 : ℝ)) zero_lt_one
      rw [h]
      constructor <;> intro h' <;> linarith
    exact hcomp.trans hpowiff
  have hIoc : IntegrableOn (fun x : ℝ => integrand1_5 k x) (Set.Ioc (0 : ℝ) 1) ↔
      IntegrableOn (fun x : ℝ => integrand1_5 k x) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_Ioc_iff_integrableOn_Ioo (f := fun x : ℝ => integrand1_5 k x) (b := (1 : ℝ))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num),
    integrableOn_union, hIoc, hleft, hright]
  constructor
  · rintro ⟨h3, h1⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h3, h1⟩

end

end awesome_exams.ma117.final.y2020_fall.p1_5
