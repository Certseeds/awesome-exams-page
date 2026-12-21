module

public import awesome_exams.ma127.final.y2023_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p7

open MeasureTheory Filter Set
open scoped Topology

public section


private lemma prodCongr_apply_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (p : α × γ) :
    (MeasurableEquiv.prodCongr ab cd) p = (ab p.1, cd p.2) := by rfl

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

private noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2

private noncomputable def E3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  e3.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)

private lemma e3_apply (p : Fin 3 → ℝ) : e3 p = (p 2, Fin.removeNth 2 p) := by
  rw [e3, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]

private lemma E3_apply_1 (p : Fin 3 → ℝ) : (E3 p).1 = p 2 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  rfl

private lemma E3_apply_2_1 (p : Fin 3 → ℝ) : (E3 p).2.1 = p 0 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 2 p) 0 = p 0
  rw [Fin.removeNth_apply]
  have h0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [h0]

private lemma E3_apply_2_2 (p : Fin 3 → ℝ) : (E3 p).2.2 = p 1 := by
  rw [E3, MeasurableEquiv.trans_apply, e3_apply, prodCongr_apply_eq]
  dsimp [e2]
  rw [MeasurableEquiv.finTwoArrow_apply]
  change (Fin.removeNth 2 p) 1 = p 1
  rw [Fin.removeNth_apply]
  have h1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  rw [h1]

private lemma E3_mp : MeasurePreserving E3 (volume : Measure (Fin 3 → ℝ)) volume := by
  have h3 : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 : MeasurePreserving e2 (volume : Measure (Fin 2 → ℝ))
      (volume : Measure (ℝ × ℝ)) := volume_preserving_finTwoArrow ℝ
  have hid : MeasurePreserving (MeasurableEquiv.refl ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ) := MeasurePreserving.id (volume : Measure ℝ)
  have hp := hid.prod h2
  have hprod : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    convert hp using 1
    rfl
  have hcomp := hprod.comp h3
  convert hcomp using 1
  funext p
  rfl

private lemma theta_cos_zero :
    (∫ θ : ℝ, Real.cos θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi) ≤ Real.pi)]
  rw [integral_cos]
  simp

private lemma theta_sin_sq :
    (∫ θ : ℝ, Real.sin θ ^ 2 ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi))) = Real.pi := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi) ≤ Real.pi)]
  rw [integral_sin_sq]
  simp only [Real.sin_neg, Real.sin_pi, neg_zero]
  ring


private lemma disk_measurable (R : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
  have hcont : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  exact measurableSet_le hcont.measurable measurable_const

private lemma disk_area (R : ℝ) (hR : 0 ≤ R) :
    (∫ _ in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}, (1 : ℝ)) = Real.pi * R ^ 2 := by
  let S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  have hSmeas : MeasurableSet S := disk_measurable R
  have hstep1 : (∫ q in S, (1 : ℝ)) = ∫ q : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) q :=
    (integral_indicator hSmeas).symm
  change (∫ q in S, (1 : ℝ)) = Real.pi * R ^ 2
  rw [hstep1]
  have hstep2 : (∫ q : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) q) =
      ∫ p in polarCoord.target, p.1 • S.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p) :=
    (integral_comp_polarCoord_symm (S.indicator (fun _ => (1 : ℝ)))).symm
  rw [hstep2]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • S.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p))
      (fun p : ℝ × ℝ => (if p.1 ≤ R then p.1 else 0) * 1)
      polarCoord.target := by
    intro p hp
    change p.1 • S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (polarCoord.symm p) =
      (if p.1 ≤ R then p.1 else 0) * 1
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmemS : polarCoord.symm p ∈ S ↔ p.1 ≤ R := by
      dsimp [S]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - R), hrpos, h, hR]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le, hR]
    by_cases hle : p.1 ≤ R
    · have hmem : polarCoord.symm p ∈ S := hmemS.mpr hle
      rw [Set.indicator_of_mem hmem]
      simp [hle]
    · have hnot : polarCoord.symm p ∉ S := fun h => hle (hmemS.mp h)
      rw [Set.indicator_of_notMem hnot]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq]
  rw [polarCoord_target]
  have hsep : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ R then p.1 else 0) * 1) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ R then r else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => (if r ≤ R then r else 0)) (fun _ : ℝ => (1 : ℝ))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ R then r else 0)) = R ^ 2 / 2 := by
    have hind : (fun r : ℝ => if r ≤ R then r else 0) = (Iic R).indicator (id : ℝ → ℝ) := by
      funext r; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic R = Ioc (0 : ℝ) R := by
      ext r; simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le hR]
    change (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2
    rw [integral_id]
    ring
  have htheta_int : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    rw [max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [hr_int, htheta_int]
  ring

private lemma disk7_eq : disk7 = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (1 : ℝ) ^ 2} := by
  ext q
  simp [disk7]

private lemma integrable_if_le_one_Ioi {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun r : ℝ => if r ≤ 1 then g r else 0) (volume.restrict (Ioi (0 : ℝ))) := by
  have hind : (fun r : ℝ => if r ≤ 1 then g r else 0) = (Iic (1 : ℝ)).indicator g := by
    funext r
    simp [Set.indicator]
  rw [hind, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  have hsub : Iic (1 : ℝ) ∩ Ioi (0 : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨le_of_lt hr.2, hr.1⟩
  exact hg.integrableOn_Icc.mono_set hsub

private lemma disk7_integral_polar (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ)
    (h1 : Continuous g₁) (h2 : Continuous g₂)
    (heq : ∀ r θ, 0 < r → r ≤ 1 →
      r * f (r * Real.cos θ, r * Real.sin θ) =
        g₁ r * Real.cos θ + g₂ r * Real.sin θ ^ 2) :
    (∫ q in disk7, f q) = Real.pi * ∫ r in (0 : ℝ)..1, g₂ r := by
  have hSmeas : MeasurableSet disk7 := by
    rw [disk7_eq]
    exact disk_measurable 1
  rw [← integral_indicator hSmeas, ← integral_comp_polarCoord_symm]
  have hEq : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • disk7.indicator f (polarCoord.symm p))
      (fun p : ℝ × ℝ =>
        (if p.1 ≤ 1 then g₁ p.1 else 0) * Real.cos p.2 +
          (if p.1 ≤ 1 then g₂ p.1 else 0) * Real.sin p.2 ^ 2)
      polarCoord.target := by
    intro p hp
    dsimp only
    rw [polarCoord_target] at hp
    have hrpos : 0 < p.1 := hp.1
    have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have hmem : polarCoord.symm p ∈ disk7 ↔ p.1 ≤ 1 := by
      dsimp [disk7]
      rw [hnorm]
      constructor
      · intro h; nlinarith [sq_nonneg (p.1 - 1), hrpos, h]
      · intro h; nlinarith [mul_le_mul_of_nonneg_left h hrpos.le]
    by_cases hle : p.1 ≤ 1
    · rw [Set.indicator_of_mem (hmem.mpr hle), smul_eq_mul]
      simp only [hle, ↓reduceIte]
      rw [polarCoord_symm_apply]
      exact heq p.1 p.2 hrpos hle
    · rw [Set.indicator_of_notMem (fun h => hle (hmem.mp h))]
      simp [hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq, polarCoord_target]
  have hint1 : Integrable (fun p : ℝ × ℝ => (if p.1 ≤ 1 then g₁ p.1 else 0) * Real.cos p.2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (integrable_if_le_one_Ioi h1).mul_prod
      (Real.continuous_cos.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have hint2 : Integrable (fun p : ℝ × ℝ => (if p.1 ≤ 1 then g₂ p.1 else 0) * Real.sin p.2 ^ 2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (integrable_if_le_one_Ioi h2).mul_prod
      ((by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ 2).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
  rw [integral_add hint1 hint2]
  have hsep1 : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then g₁ p.1 else 0) * Real.cos p.2) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then g₁ r else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => if r ≤ 1 then g₁ r else 0) (fun θ : ℝ => Real.cos θ)
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  have hsep2 : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (if p.1 ≤ 1 then g₂ p.1 else 0) * Real.sin p.2 ^ 2) =
      (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then g₂ r else 0)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, Real.sin θ ^ 2 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ => if r ≤ 1 then g₂ r else 0) (fun θ : ℝ => Real.sin θ ^ 2)
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [hsep1, hsep2, theta_cos_zero, theta_sin_sq, mul_zero, zero_add]
  have hr_int : (∫ r in Ioi (0 : ℝ), (if r ≤ 1 then g₂ r else 0)) = ∫ r in (0 : ℝ)..1, g₂ r := by
    have hind : (fun r : ℝ => if r ≤ 1 then g₂ r else 0) = (Iic (1 : ℝ)).indicator g₂ := by
      funext r
      simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioi (0 : ℝ) ∩ Iic (1 : ℝ) = Ioc (0 : ℝ) 1 := by
      ext r
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [hinter, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hr_int, mul_comm]

private lemma tangentUTop7_eq (u v : ℝ) : tangentUTop7 u v = ![1, 0, -8 * u] := by
  funext i
  fin_cases i
  · unfold tangentUTop7 surfTop7
    simp
  · unfold tangentUTop7 surfTop7
    simp
  · unfold tangentUTop7 surfTop7
    have h : HasDerivAt (fun s : ℝ => 4 - 4 * (s ^ 2 + v ^ 2)) (-8 * u) u := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
      have hmul := hs.const_mul (4 : ℝ)
      have hsub := hmul.const_sub (4 : ℝ)
      convert hsub using 1
      ring
    simpa using h.deriv

private lemma tangentVTop7_eq (u v : ℝ) : tangentVTop7 u v = ![0, 1, -8 * v] := by
  funext i
  fin_cases i
  · unfold tangentVTop7 surfTop7
    simp
  · unfold tangentVTop7 surfTop7
    simp
  · unfold tangentVTop7 surfTop7
    have h : HasDerivAt (fun s : ℝ => 4 - 4 * (u ^ 2 + s ^ 2)) (-8 * v) v := by
      have hs : HasDerivAt (fun s : ℝ => u ^ 2 + s ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v).const_add (u ^ 2)
      have hmul := hs.const_mul (4 : ℝ)
      have hsub := hmul.const_sub (4 : ℝ)
      convert hsub using 1
      ring
    simpa using h.deriv

private lemma normalTop7_eq (u v : ℝ) : normalTop7 u v = ![8 * u, 8 * v, 1] := by
  unfold normalTop7 cross3
  rw [tangentUTop7_eq, tangentVTop7_eq]
  funext i
  fin_cases i <;> simp

private lemma tangentUBot7_eq (u v : ℝ) :
    tangentUBot7 u v = ![1, 0, 4 * u * (u ^ 2 + v ^ 2)] := by
  funext i
  fin_cases i
  · unfold tangentUBot7 surfBot7
    simp
  · unfold tangentUBot7 surfBot7
    simp
  · unfold tangentUBot7 surfBot7
    have h : HasDerivAt (fun s : ℝ => (s ^ 2 + v ^ 2) ^ 2 - 1) (4 * u * (u ^ 2 + v ^ 2)) u := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
      have hsq := (hs.pow 2).sub_const (1 : ℝ)
      convert hsq using 1
      ring
    simpa using h.deriv

private lemma tangentVBot7_eq (u v : ℝ) :
    tangentVBot7 u v = ![0, 1, 4 * v * (u ^ 2 + v ^ 2)] := by
  funext i
  fin_cases i
  · unfold tangentVBot7 surfBot7
    simp
  · unfold tangentVBot7 surfBot7
    simp
  · unfold tangentVBot7 surfBot7
    have h : HasDerivAt (fun s : ℝ => (u ^ 2 + s ^ 2) ^ 2 - 1) (4 * v * (u ^ 2 + v ^ 2)) v := by
      have hs : HasDerivAt (fun s : ℝ => u ^ 2 + s ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v).const_add (u ^ 2)
      have hsq := (hs.pow 2).sub_const (1 : ℝ)
      convert hsq using 1
      ring
    simpa using h.deriv

private lemma normalBot7_eq (u v : ℝ) :
    normalBot7 u v = ![4 * u * (u ^ 2 + v ^ 2), 4 * v * (u ^ 2 + v ^ 2), -1] := by
  unfold normalBot7 cross3
  rw [tangentUBot7_eq, tangentVBot7_eq]
  funext i
  fin_cases i <;> simp

private lemma top_flux_eq :
    (∫ p in disk7, dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2)) = 4 * Real.pi := by
  have hpolar := disk7_integral_polar
    (fun p : ℝ × ℝ => dot3 (vecF7 (surfTop7 p.1 p.2)) (normalTop7 p.1 p.2))
    (fun r : ℝ => 32 * r ^ 2 - 32 * r ^ 4)
    (fun r : ℝ => 24 * r ^ 5)
    (by fun_prop) (by fun_prop)
    (fun r θ _ _ => by
      rw [normalTop7_eq]
      unfold dot3 vecF7 surfTop7
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have htrig := Real.cos_sq_add_sin_sq θ
      linear_combination
        (-32 * r ^ 4 * Real.cos θ + 24 * r ^ 5 * Real.sin θ ^ 2) * htrig)
  rw [hpolar, intervalIntegral.integral_const_mul, integral_pow]
  ring

private lemma bot_flux_eq :
    (∫ p in disk7, dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2)) = 4 * Real.pi / 3 := by
  have hpolar := disk7_integral_polar
    (fun p : ℝ × ℝ => dot3 (vecF7 (surfBot7 p.1 p.2)) (normalBot7 p.1 p.2))
    (fun r : ℝ => 4 * r ^ 8 - 4 * r ^ 4)
    (fun r : ℝ => 8 * r ^ 7 + 8 * r ^ 5 - 4 * r ^ 3)
    (by fun_prop) (by fun_prop)
    (fun r θ _ _ => by
      rw [normalBot7_eq]
      unfold dot3 vecF7 surfBot7
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have htrig := Real.cos_sq_add_sin_sq θ
      linear_combination
        (4 * r ^ 8 * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
          4 * r ^ 8 * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          (4 * r ^ 8 * Real.cos θ - 4 * r ^ 4 * Real.cos θ) +
          (8 * r ^ 7 * Real.sin θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            8 * r ^ 7 * Real.sin θ ^ 2 + 8 * r ^ 5 * Real.sin θ ^ 2)) * htrig)
  rw [hpolar]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => r ^ 8 + (4 / 3) * r ^ 6 - r ^ 4)
        (8 * r ^ 7 + 8 * r ^ 5 - 4 * r ^ 3) r := by
    intro r _
    have h8 := hasDerivAt_pow 8 r
    have h6 := (hasDerivAt_pow 6 r).const_mul (4 / 3 : ℝ)
    have h4 := hasDerivAt_pow 4 r
    convert (h8.add h6).sub h4 using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ => 8 * r ^ 7 + 8 * r ^ 5 - 4 * r ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ => 8 * r ^ 7 + 8 * r ^ 5 - 4 * r ^ 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma boundaryFlux7_eq : boundaryFlux7 = 16 * Real.pi / 3 := by
  unfold boundaryFlux7
  rw [top_flux_eq, bot_flux_eq]
  ring




private lemma partial7_zero_aux (p : P3) :
    partial7 (fun q : P3 => vecF7 q 0) 0 p = p 1 ^ 2 := by
  have hfun : (fun t : ℝ => vecF7 (Function.update p 0 (p 0 + t)) 0) =
      fun t : ℝ => p 1 ^ 2 * t + (p 2 + p 0 * p 1 ^ 2) := by
    funext t
    simp [vecF7, Function.update]
    ring
  unfold partial7
  rw [hfun]
  simp

private lemma partial7_one_aux (p : P3) :
    partial7 (fun q : P3 => vecF7 q 1) 1 p = 2 + 3 * p 1 ^ 2 := by
  have hfun : (fun t : ℝ => vecF7 (Function.update p 1 (p 1 + t)) 1) =
      fun t : ℝ => 2 * (p 1 + t) + (p 1 + t) ^ 3 := by
    funext t
    simp [vecF7, Function.update]
  unfold partial7
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  have hlin : HasDerivAt (fun t : ℝ => 2 * (p 1 + t)) (2 * 1) 0 := harg.const_mul 2
  have hpow : HasDerivAt (fun t : ℝ => (p 1 + t) ^ 3)
      (3 * (p 1 + 0) ^ (3 - 1) * 1) 0 := harg.pow 3
  have hsum := hlin.add hpow
  have hfun2 : ((fun t : ℝ => 2 * (p 1 + t)) +
      fun t : ℝ => (p 1 + t) ^ 3) =
      fun t : ℝ => 2 * (p 1 + t) + (p 1 + t) ^ 3 := by
    funext t
    rfl
  rw [hfun2] at hsum
  rw [hsum.deriv]
  ring

private lemma partial7_two_aux (p : P3) :
    partial7 (fun q : P3 => vecF7 q 2) 2 p = -4 * p 1 ^ 2 := by
  have hfun : (fun t : ℝ => vecF7 (Function.update p 2 (p 2 + t)) 2) =
      fun t : ℝ => (-4 * p 1 ^ 2) * (p 2 + t) := by
    funext t
    simp [vecF7, Function.update]
    ring
  unfold partial7
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
  have hmul := harg.const_mul (-4 * p 1 ^ 2)
  rw [hmul.deriv]
  ring

private lemma divF7_eq (p : P3) : divF7 p = 2 := by
  unfold divF7
  simp only [Fin.sum_univ_three]
  rw [partial7_zero_aux p, partial7_one_aux p, partial7_two_aux p]
  ring

private noncomputable def D7 : Set (ℝ × (ℝ × ℝ)) :=
  {q | (q.2.1 ^ 2 + q.2.2 ^ 2) ^ 2 - 1 ≤ q.1 ∧
    q.1 ≤ 4 - 4 * (q.2.1 ^ 2 + q.2.2 ^ 2)}

private lemma preimage_D7 : E3 ⁻¹' D7 = region7 := by
  ext p
  simp only [mem_preimage, D7, region7, mem_ofPred_eq]
  rw [E3_apply_1 p, E3_apply_2_1 p, E3_apply_2_2 p]

private lemma D7_measurable : MeasurableSet D7 := by
  have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × (ℝ × ℝ) =>
      4 - 4 * (q.2.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
  have h3 : Continuous fun q : ℝ × (ℝ × ℝ) =>
      (q.2.1 ^ 2 + q.2.2 ^ 2) ^ 2 - 1 := by fun_prop
  exact (measurableSet_le h3.measurable h1.measurable).inter
    (measurableSet_le h1.measurable h2.measurable)

private def box7 : Set (ℝ × (ℝ × ℝ)) :=
  Set.Icc (-1 : ℝ) 4 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)

private lemma box7_compact : IsCompact box7 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma box7_measurable : MeasurableSet box7 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma D7_subset_box : D7 ⊆ box7 := by
  intro q hq
  rcases hq with ⟨hlo, hhi⟩
  let s : ℝ := q.2.1 ^ 2 + q.2.2 ^ 2
  have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
  have hbound : s ^ 2 + 4 * s - 5 ≤ 0 := by
    dsimp [s]
    nlinarith [hlo, hhi]
  have hs_le1 : s ≤ 1 := by
    by_contra hle
    have hgt : 1 < s := lt_of_not_ge hle
    have hprod : 0 < (s - 1) * (s + 5) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hbound, hprod]
  have hx2 : q.2.1 ^ 2 ≤ 1 := by
    dsimp [s] at hs_le1
    nlinarith [hs_le1, sq_nonneg q.2.2]
  have hy2 : q.2.2 ^ 2 ≤ 1 := by
    dsimp [s] at hs_le1
    nlinarith [hs_le1, sq_nonneg q.2.1]
  have hx : -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one q.2.1).mp hx2)
  have hy : -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one q.2.2).mp hy2)
  have hzlo : -1 ≤ q.1 := by
    have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    dsimp [s] at hs2_nonneg
    linarith [hlo]
  have hzhi : q.1 ≤ 4 := by
    have h4s : 0 ≤ 4 * s := by positivity
    dsimp [s] at h4s
    linarith [hhi]
  exact ⟨⟨hzlo, hzhi⟩, ⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩⟩⟩

private lemma setIntegral_region7_eq (F : (Fin 3 → ℝ) → ℝ)
    (G : ℝ × (ℝ × ℝ) → ℝ) (hFG : ∀ p, F p = G (E3 p)) :
    (∫ p in region7, F p) = ∫ q in D7, G q := by
  have hmeas : MeasurableSet region7 := by
    rw [← preimage_D7]
    exact D7_measurable.preimage E3.measurable
  have h := E3_mp.setIntegral_preimage_emb E3.measurableEmbedding G D7
  rw [preimage_D7] at h
  rw [← h]
  refine setIntegral_congr_fun hmeas ?_
  intro p _
  exact hFG p

private lemma integral_D7_eq_iterated (F : ℝ × (ℝ × ℝ) → ℝ)
    (hFmeas : Measurable F) (hFbd : ∀ q, q ∈ D7 → |F q| ≤ 1) :
    (∫ q in D7, F q) =
      ∫ z : ℝ, (∫ xy : ℝ × ℝ, D7.indicator F (z, xy)) := by
  have hDmeas := D7_measurable
  rw [← integral_indicator hDmeas]
  have hmeasInd : Measurable (D7.indicator F) := hFmeas.indicator hDmeas
  have hboundInd : ∀ q, ‖D7.indicator F q‖ ≤ (1 : ℝ) := by
    intro q
    by_cases hq : q ∈ D7
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact hFbd q hq
    · rw [Set.indicator_of_notMem hq, norm_zero]
      norm_num
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box7) := by
    rw [isFiniteMeasure_restrict]
    exact box7_compact.measure_lt_top.ne
  have hIntB : Integrable (D7.indicator F)
      ((volume : Measure (ℝ × (ℝ × ℝ))).restrict box7) :=
    Integrable.of_bound hmeasInd.aestronglyMeasurable 1 (Eventually.of_forall hboundInd)
  have hEqFun : box7.indicator (D7.indicator F) = D7.indicator F := by
    funext q
    by_cases hq : q ∈ D7
    · rw [Set.indicator_of_mem (D7_subset_box hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      by_cases hb : q ∈ box7
      · rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hq]
      · rw [Set.indicator_of_notMem hb]
  have hIntBox : Integrable (box7.indicator (D7.indicator F))
      (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff box7_measurable).mpr hIntB
  have hIntGlobal : Integrable (D7.indicator F) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rwa [hEqFun] at hIntBox
  have hIntProd : Integrable (D7.indicator F)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntGlobal
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (f := D7.indicator F) hIntProd]

private noncomputable def slice7 (z : ℝ) : Set (ℝ × ℝ) := {q | (z, q) ∈ D7}

private lemma slice7_measurable (z : ℝ) : MeasurableSet (slice7 z) := by
  have hcont : Continuous fun q : ℝ × ℝ => (z, q) :=
    continuous_const.prodMk continuous_id
  exact D7_measurable.preimage hcont.measurable

private lemma slice7_eq_disk {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 4) :
    slice7 z = {q : ℝ × ℝ |
      q.1 ^ 2 + q.2 ^ 2 ≤ min (Real.sqrt (z + 1)) ((4 - z) / 4)} := by
  ext q
  simp only [slice7, D7, mem_ofPred_eq]
  have hz_lo : -1 ≤ z := hz.1
  have hz_hi : z ≤ 4 := hz.2
  have hz1_nonneg : 0 ≤ z + 1 := by linarith
  have hs_nonneg : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
  constructor
  · intro h
    have h1 : q.1 ^ 2 + q.2 ^ 2 ≤ Real.sqrt (z + 1) := by
      rw [Real.le_sqrt hs_nonneg hz1_nonneg]
      linarith [h.1]
    have h2 : q.1 ^ 2 + q.2 ^ 2 ≤ (4 - z) / 4 := by linarith [h.2]
    exact le_min h1 h2
  · intro h
    have h1le : q.1 ^ 2 + q.2 ^ 2 ≤ Real.sqrt (z + 1) :=
      le_trans h (min_le_left _ _)
    have h2le : q.1 ^ 2 + q.2 ^ 2 ≤ (4 - z) / 4 :=
      le_trans h (min_le_right _ _)
    have h1 : (q.1 ^ 2 + q.2 ^ 2) ^ 2 ≤ z + 1 :=
      (Real.le_sqrt hs_nonneg hz1_nonneg).mp h1le
    constructor
    · linarith
    · linarith

private lemma min_radius7_nonneg {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 4) :
    0 ≤ min (Real.sqrt (z + 1)) ((4 - z) / 4) := by
  apply le_min_iff.mpr
  constructor
  · exact Real.sqrt_nonneg _
  · linarith [hz.2]

private lemma slice7_empty_of_notMem_Icc {z : ℝ} (hz : z ∉ Set.Icc (-1 : ℝ) 4) :
    slice7 z = ∅ := by
  have hcases : z < -1 ∨ 4 < z := by
    by_cases h1 : z < -1
    · exact Or.inl h1
    · right
      by_contra h4
      exact hz ⟨le_of_not_gt h1, le_of_not_gt h4⟩
  ext q
  simp only [slice7, D7, mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  rcases hcases with hlt | hgt
  · have hsq : 0 ≤ (q.1 ^ 2 + q.2 ^ 2) ^ 2 := sq_nonneg _
    linarith [h.1]
  · have hnn : 0 ≤ 4 * (q.1 ^ 2 + q.2 ^ 2) := by positivity
    linarith [h.2]

private noncomputable def innerVol7 (z : ℝ) : ℝ :=
  ∫ xy : ℝ × ℝ, D7.indicator (fun _ => (1 : ℝ)) (z, xy)

private lemma innerVol7_eq (z : ℝ) :
    innerVol7 z = (Set.Icc (-1 : ℝ) 4).indicator
      (fun z : ℝ => Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4)) z := by
  have hfun : (fun xy : ℝ × ℝ => D7.indicator (fun _ => (1 : ℝ)) (z, xy)) =
      (slice7 z).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    funext xy
    by_cases h : (z, xy) ∈ D7
    · have h' : xy ∈ slice7 z := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : xy ∉ slice7 z := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [innerVol7, hfun, integral_indicator (slice7_measurable z)]
  by_cases hIcc : z ∈ Set.Icc (-1 : ℝ) 4
  · rw [Set.indicator_of_mem hIcc]
    let R : ℝ := Real.sqrt (min (Real.sqrt (z + 1)) ((4 - z) / 4))
    have hmin := min_radius7_nonneg hIcc
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = min (Real.sqrt (z + 1)) ((4 - z) / 4) := Real.sq_sqrt hmin
    have hset : slice7 z = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} := by
      rw [slice7_eq_disk hIcc, hR2]
    rw [hset, disk_area R hR, hR2]
  · rw [Set.indicator_of_notMem hIcc, slice7_empty_of_notMem_Icc hIcc]
    simp

private lemma sqrt_integral_segment :
    (∫ z in (-1 : ℝ)..0, Real.sqrt (z + 1)) = 2 / 3 := by
  have hcomp : (∫ x in (-1 : ℝ)..0, Real.sqrt (x + 1)) =
      ∫ x in (0 : ℝ)..1, Real.sqrt x := by
    rw [intervalIntegral.integral_comp_add_right (f := Real.sqrt)
      (a := (-1 : ℝ)) (b := 0) (d := 1)]
    norm_num
  rw [hcomp]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num [Real.zero_rpow, Real.one_rpow]

private lemma linear_integral_segment :
    (∫ z in (0 : ℝ)..4, (1 - z / 4)) = 2 := by
  have hfun : (fun z : ℝ => 1 - z / 4) = fun z : ℝ => 1 - (1 / 4) * z := by
    funext z
    ring
  rw [hfun]
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 4 :=
    continuous_const.intervalIntegrable _ _
  have hlin : IntervalIntegrable (fun z : ℝ => (1 / 4) * z) volume 0 4 :=
    (by fun_prop : Continuous fun z : ℝ => (1 / 4 : ℝ) * z).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hconst hlin]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma volume7_eq : (∫ _p in region7, (1 : ℝ)) = 8 * Real.pi / 3 := by
  rw [setIntegral_region7_eq (fun _ : P3 => (1 : ℝ))
    (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) (by intro p; rfl)]
  have hmeas : Measurable fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ) := measurable_const
  have hbd : ∀ q, q ∈ D7 →
      |(fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) q| ≤ 1 := by
    intro q _
    simp
  rw [integral_D7_eq_iterated (fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) hmeas hbd]
  change (∫ z : ℝ, innerVol7 z) = 8 * Real.pi / 3
  simp_rw [innerVol7_eq]
  rw [integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 4)]
  have hcont : Continuous fun z : ℝ =>
      Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4) := by fun_prop
  have hInt1 : IntervalIntegrable
      (fun z : ℝ => Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4))
      volume (-1 : ℝ) 0 := hcont.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable
      (fun z : ℝ => Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4))
      volume (0 : ℝ) 4 := hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hfirst : (∫ z in (-1 : ℝ)..0, Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4)) =
      ∫ z in (-1 : ℝ)..0, Real.pi * Real.sqrt (z + 1) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' : -1 ≤ z ∧ z ≤ 0 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hz
    have hle : Real.sqrt (z + 1) ≤ (4 - z) / 4 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith [hz'.2]
      · have hprod : 0 ≤ (-z) * (24 - z) :=
          mul_nonneg (by linarith [hz'.2]) (by linarith [hz'.1])
        nlinarith [hprod]
    change Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4) =
      Real.pi * Real.sqrt (z + 1)
    rw [min_eq_left hle]
  rw [hfirst]
  have hsecond : (∫ z in (0 : ℝ)..4, Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4)) =
      ∫ z in (0 : ℝ)..4, Real.pi * (1 - z / 4) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' : 0 ≤ z ∧ z ≤ 4 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] using hz
    have hle : (4 - z) / 4 ≤ Real.sqrt (z + 1) := by
      rw [Real.le_sqrt (by linarith [hz'.2]) (by linarith [hz'.1])]
      have hprod : (-z) * (24 - z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hz'.1]) (by linarith [hz'.2])
      nlinarith [hprod]
    change Real.pi * min (Real.sqrt (z + 1)) ((4 - z) / 4) =
      Real.pi * (1 - z / 4)
    rw [min_eq_right hle]
    congr 1
    ring
  rw [hsecond]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [sqrt_integral_segment, linear_integral_segment]
  ring

theorem p7 : p7_stmt := by
  unfold p7_stmt
  refine ⟨boundaryFlux7_eq, ?_⟩
  have hdiv : (fun p : P3 => divF7 p) = fun _ : P3 => (2 : ℝ) := by
    funext p
    exact divF7_eq p
  rw [hdiv]
  have hconst : (∫ _p in region7, (2 : ℝ)) = 2 * (∫ _p in region7, (1 : ℝ)) := by
    have hfun : (fun _ : P3 => (2 : ℝ)) = fun _ : P3 => 2 * (1 : ℝ) := by
      funext p
      norm_num
    rw [hfun]
    rw [integral_const_mul]
  rw [hconst, volume7_eq]
  ring

end
end awesome_exams.ma127.final.y2023_spring.p7
