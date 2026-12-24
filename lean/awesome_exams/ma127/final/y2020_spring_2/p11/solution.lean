module

public import awesome_exams.ma127.final.y2020_spring_2.p11.statement

import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p11

open MeasureTheory Set
open scoped Interval

public section

/-! ### Part 1: 散度计算与三维 Lebesgue 散度积分 -/

private lemma partial11_0 (p : P3) :
    partial11 (fun q => vecField11 q 0) 0 p = p 1 := by
  unfold partial11
  have hfun : (fun s : ℝ => vecField11 (Function.update p 0 s) 0) =
      fun s : ℝ => s * p 1 := by
    funext s
    simp [vecField11]
  rw [hfun]
  simp

private lemma partial11_1 (p : P3) :
    partial11 (fun q => vecField11 q 1) 1 p = 2 * p 1 := by
  unfold partial11
  have hfun : (fun s : ℝ => vecField11 (Function.update p 1 s) 1) =
      fun s : ℝ => s ^ 2 + Real.exp (p 0 * (p 2) ^ 2) := by
    funext s
    simp [vecField11]
  rw [hfun]
  have h0 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * p 1) (p 1) := by
    simpa using hasDerivAt_pow 2 (p 1)
  have hdiff : HasDerivAt (fun s : ℝ => s ^ 2 + Real.exp (p 0 * (p 2) ^ 2))
      (2 * p 1) (p 1) := by
    simpa using h0.add_const (Real.exp (p 0 * (p 2) ^ 2))
  exact hdiff.deriv

private lemma partial11_2 (p : P3) :
    partial11 (fun q => vecField11 q 2) 2 p = 0 := by
  unfold partial11
  have hfun : (fun s : ℝ => vecField11 (Function.update p 2 s) 2) =
      fun _ : ℝ => Real.sin (p 0 * p 1) := by
    funext s
    simp [vecField11]
  rw [hfun]
  simp

private lemma divF11_eq (p : P3) : divF11 p = 3 * p 1 := by
  unfold divF11
  rw [partial11_0 p, partial11_1 p, partial11_2 p]
  ring

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

private noncomputable def e3x : P3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0

private noncomputable def E3x : P3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  e3x.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)

private lemma E3x_apply_1 (p : P3) : (E3x p).1 = p 0 := by
  rfl

private lemma E3x_apply_2_1 (p : P3) : (E3x p).2.1 = p 1 := by
  change (Fin.removeNth 0 p) 0 = p 1
  rw [Fin.removeNth_apply]
  have h0 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  rw [h0]

private lemma E3x_apply_2_2 (p : P3) : (E3x p).2.2 = p 2 := by
  change (Fin.removeNth 0 p) 1 = p 2
  rw [Fin.removeNth_apply]
  have h1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  rw [h1]

private lemma E3x_mp : MeasurePreserving E3x (volume : Measure P3) volume := by
  have h3 : MeasurePreserving e3x (volume : Measure P3)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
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
  exact hprod.comp h3

private def D11 : Set (ℝ × (ℝ × ℝ)) :=
  {q : ℝ × (ℝ × ℝ) |
    0 ≤ q.2.2 ∧ q.2.2 ≤ 1 - q.1 ^ 2 ∧
      0 ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ 2}

private lemma preimage_D11 : E3x ⁻¹' D11 = region11 := by
  ext p
  simp only [Set.mem_preimage, D11, region11, Set.mem_ofPred_eq]
  rw [E3x_apply_1 p, E3x_apply_2_1 p, E3x_apply_2_2 p]

private lemma D11_closed : IsClosed D11 := by
  have h1 : IsClosed {q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.2.2} :=
    isClosed_le continuous_const (continuous_snd.comp continuous_snd)
  have h2 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2.2 ≤ 1 - q.1 ^ 2} := by
    have hrhs : Continuous fun q : ℝ × (ℝ × ℝ) => 1 - q.1 ^ 2 := by fun_prop
    exact isClosed_le (continuous_snd.comp continuous_snd) hrhs
  have h3 : IsClosed {q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.2.1} :=
    isClosed_le continuous_const (continuous_fst.comp continuous_snd)
  have h4 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2.1 + q.2.2 ≤ 2} := by
    have hlhs : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 + q.2.2 := by fun_prop
    exact isClosed_le hlhs continuous_const
  have hD : D11 =
      {q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.2.2} ∩
      ({q : ℝ × (ℝ × ℝ) | q.2.2 ≤ 1 - q.1 ^ 2} ∩
       ({q : ℝ × (ℝ × ℝ) | (0 : ℝ) ≤ q.2.1} ∩
        {q : ℝ × (ℝ × ℝ) | q.2.1 + q.2.2 ≤ 2})) := by
    ext q
    simp [D11]
  rw [hD]
  exact h1.inter (h2.inter (h3.inter h4))

private lemma D11_measurable : MeasurableSet D11 := D11_closed.measurableSet

private lemma D11_compact : IsCompact D11 := by
  let box : Set (ℝ × (ℝ × ℝ)) :=
    Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine IsCompact.of_isClosed_subset hbox D11_closed ?_
  intro q hq
  rcases hq with ⟨hz0, hz1, hy0, hyz⟩
  have hx2 : q.1 ^ 2 ≤ 1 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨⟨hy0, by linarith⟩, ⟨hz0, by nlinarith [sq_nonneg q.1]⟩⟩⟩ <;> nlinarith

private lemma integral_middle_div (x : ℝ) :
    (∫ z in (0 : ℝ)..(1 - x ^ 2), (3 / 2) * (2 - z) ^ 2) =
      (1 / 2) * (8 - (1 + x ^ 2) ^ 3) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun s : ℝ => -(1 / 2) * (2 - s) ^ 3)
      ((3 / 2) * (2 - z) ^ 2) z := by
    intro z
    have hsub : HasDerivAt (fun s : ℝ => 2 - s) (-1 : ℝ) z := by
      simpa using (hasDerivAt_id' z).const_sub 2
    have hcomp := HasDerivAt.comp z (hasDerivAt_pow 3 (2 - z)) hsub
    have hpow : HasDerivAt (fun s : ℝ => (2 - s) ^ 3) (-3 * (2 - z) ^ 2) z := by
      convert hcomp using 1
      · funext s
        simp
      · norm_num
    have hmul := hpow.const_mul (-(1 / 2))
    convert hmul using 1
    ring
  calc
    (∫ z in (0 : ℝ)..(1 - x ^ 2), (3 / 2) * (2 - z) ^ 2)
        = (-(1 / 2) * (2 - (1 - x ^ 2)) ^ 3) - (-(1 / 2) * (2 - 0) ^ 3) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => -(1 / 2) * (2 - s) ^ 3) ?_ ?_
          · intro z _
            exact hderiv z
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = (1 / 2) * (8 - (1 + x ^ 2) ^ 3) := by ring

private lemma hasDerivAt_poly (x : ℝ) :
    HasDerivAt (fun s : ℝ => (7 : ℝ) * s - s ^ 3 - (3 / 5 : ℝ) * s ^ 5 - (1 / 7 : ℝ) * s ^ 7)
      ((7 : ℝ) - 3 * x ^ 2 - 3 * x ^ 4 - x ^ 6) x := by
  have h7 : HasDerivAt (fun s : ℝ => (7 : ℝ) * s) (7 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (7 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h5 : HasDerivAt (fun s : ℝ => (3 / 5 : ℝ) * s ^ 5) (3 * x ^ 4) x := by
    have h := (hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ)
    convert h using 1
    ring
  have h7' : HasDerivAt (fun s : ℝ => (1 / 7 : ℝ) * s ^ 7) (x ^ 6) x := by
    have h := (hasDerivAt_pow 7 x).const_mul (1 / 7 : ℝ)
    convert h using 1
    ring
  convert ((h7.sub h3).sub h5).sub h7' using 1

private lemma integral_outer_div :
    (∫ x in (-1 : ℝ)..1, (1 / 2) * (8 - (1 + x ^ 2) ^ 3)) = 184 / 35 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ => (1 / 2) * ((7 : ℝ) * s - s ^ 3 -
        (3 / 5 : ℝ) * s ^ 5 - (1 / 7 : ℝ) * s ^ 7))
        ((1 / 2) * (8 - (1 + x ^ 2) ^ 3)) x := by
    intro x
    have hmul := (hasDerivAt_poly x).const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ring
  calc
    (∫ x in (-1 : ℝ)..1, (1 / 2) * (8 - (1 + x ^ 2) ^ 3))
        = ((1 / 2) * ((7 : ℝ) * 1 - 1 ^ 3 - (3 / 5 : ℝ) * 1 ^ 5 - (1 / 7 : ℝ) * 1 ^ 7)) -
          ((1 / 2) * ((7 : ℝ) * (-1) - (-1) ^ 3 -
            (3 / 5 : ℝ) * (-1) ^ 5 - (1 / 7 : ℝ) * (-1) ^ 7)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => (1 / 2) * ((7 : ℝ) * s - s ^ 3 -
              (3 / 5 : ℝ) * s ^ 5 - (1 / 7 : ℝ) * s ^ 7)) ?_ ?_
          · intro x _
            exact hderiv x
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = 184 / 35 := by norm_num

private lemma integral_region11_divF11 :
    (∫ p in region11, divF11 p) = 184 / 35 := by
  have hmeasR : MeasurableSet region11 := by
    rw [← preimage_D11]
    exact D11_measurable.preimage E3x.measurable
  have h1 : (∫ p in region11, divF11 p) = ∫ p in region11, 3 * (E3x p).2.1 := by
    apply setIntegral_congr_fun hmeasR
    intro p _
    dsimp only
    rw [divF11_eq p, E3x_apply_2_1 p]
  rw [h1]
  have hpre := E3x_mp.setIntegral_preimage_emb E3x.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) => 3 * q.2.1) D11
  rw [preimage_D11] at hpre
  rw [hpre]
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q => 3 * q.2.1
  have hg : Continuous g := by fun_prop
  have hIntOn : IntegrableOn g D11 (volume : Measure (ℝ × (ℝ × ℝ))) :=
    hg.continuousOn.integrableOn_compact D11_compact
  have hIntF : Integrable (D11.indicator g) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    (integrable_indicator_iff D11_measurable).mpr hIntOn
  have hIntProd :
      Integrable (D11.indicator g)
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hIntF
  rw [(integral_indicator D11_measurable).symm, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    MeasureTheory.integral_prod (D11.indicator g) hIntProd]
  have hsliceX : ∀ x : ℝ,
      (∫ yz : ℝ × ℝ, D11.indicator g (x, yz)) =
        (Icc (-1 : ℝ) 1).indicator (fun x : ℝ => (1 / 2) * (8 - (1 + x ^ 2) ^ 3)) x := by
    intro x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      let Sx : Set (ℝ × ℝ) :=
        {yz : ℝ × ℝ | 0 ≤ yz.2 ∧ yz.2 ≤ 1 - x ^ 2 ∧ 0 ≤ yz.1 ∧ yz.1 + yz.2 ≤ 2}
      have hSx_closed : IsClosed Sx := by
        have c1 : IsClosed {yz : ℝ × ℝ | (0 : ℝ) ≤ yz.2} :=
          isClosed_le continuous_const continuous_snd
        have c2 : IsClosed {yz : ℝ × ℝ | yz.2 ≤ 1 - x ^ 2} :=
          isClosed_le continuous_snd continuous_const
        have c3 : IsClosed {yz : ℝ × ℝ | (0 : ℝ) ≤ yz.1} :=
          isClosed_le continuous_const continuous_fst
        have c4 : IsClosed {yz : ℝ × ℝ | yz.1 + yz.2 ≤ 2} :=
          isClosed_le (continuous_fst.add continuous_snd) continuous_const
        have hEq : Sx =
            {yz : ℝ × ℝ | (0 : ℝ) ≤ yz.2} ∩
            ({yz : ℝ × ℝ | yz.2 ≤ 1 - x ^ 2} ∩
             ({yz : ℝ × ℝ | (0 : ℝ) ≤ yz.1} ∩ {yz : ℝ × ℝ | yz.1 + yz.2 ≤ 2})) := by
          ext yz; simp [Sx]
        rw [hEq]
        exact c1.inter (c2.inter (c3.inter c4))
      have hSx_compact : IsCompact Sx := by
        refine IsCompact.of_isClosed_subset
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1))
          hSx_closed ?_
        intro yz hyz
        rcases hyz with ⟨hz0, hz1, hy0, hyz2⟩
        exact ⟨⟨hy0, by linarith⟩, ⟨hz0, by nlinarith [sq_nonneg x]⟩⟩
      have hfunX : (fun yz : ℝ × ℝ => D11.indicator g (x, yz)) =
          Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1) := by
        funext yz
        by_cases hmem : yz ∈ Sx
        · have hmem' : (x, yz) ∈ D11 := hmem
          simp [g, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        · have hmem' : (x, yz) ∉ D11 := hmem
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      rw [hfunX]
      have hIntSx : Integrable (Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        have hcont : Continuous fun yz : ℝ × ℝ => 3 * yz.1 := by fun_prop
        have hOn : IntegrableOn (fun yz : ℝ × ℝ => 3 * yz.1) Sx (volume : Measure (ℝ × ℝ)) :=
          hcont.continuousOn.integrableOn_compact hSx_compact
        have hInd := (integrable_indicator_iff hSx_closed.measurableSet).mpr hOn
        rwa [Measure.volume_eq_prod ℝ ℝ] at hInd
      rw [Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.integral_prod_symm (Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1)) hIntSx]
      have hsliceZ : ∀ z : ℝ,
          (∫ y : ℝ, Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1) (y, z)) =
            (Icc (0 : ℝ) (1 - x ^ 2)).indicator (fun z : ℝ => (3 / 2) * (2 - z) ^ 2) z := by
        intro z
        by_cases hz : z ∈ Icc (0 : ℝ) (1 - x ^ 2)
        · have hz2 : 0 ≤ 2 - z := by nlinarith [hz.2, sq_nonneg x]
          have hfunY : (fun y : ℝ => Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1) (y, z)) =
              (Icc (0 : ℝ) (2 - z)).indicator (fun y : ℝ => 3 * y) := by
            funext y
            by_cases hy : y ∈ Icc (0 : ℝ) (2 - z)
            · have hmem : (y, z) ∈ Sx := ⟨hz.1, hz.2, hy.1, by linarith [hy.2]⟩
              simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
            · have hmem : (y, z) ∉ Sx := fun h => hy ⟨h.2.2.1, by linarith [h.2.2.2]⟩
              simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
          rw [hfunY, integral_indicator measurableSet_Icc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hz2,
            intervalIntegral.integral_const_mul, integral_id,
            Set.indicator_of_mem hz]
          ring
        · have hfunY : (fun y : ℝ => Sx.indicator (fun yz : ℝ × ℝ => 3 * yz.1) (y, z)) =
              fun _ => 0 := by
            funext y
            have hmem : (y, z) ∉ Sx := fun h => hz ⟨h.1, h.2.1⟩
            simp [Set.indicator_of_notMem hmem]
          rw [hfunY, integral_zero, Set.indicator_of_notMem hz]
      simp_rw [hsliceZ]
      rw [integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx1,
        integral_middle_div x, Set.indicator_of_mem hx]
    · have hfunX : (fun yz : ℝ × ℝ => D11.indicator g (x, yz)) = fun _ => 0 := by
        funext yz
        have hmem : (x, yz) ∉ D11 := by
          intro h
          apply hx
          have hx2 : x ^ 2 ≤ 1 := by linarith [h.1, h.2.1]
          exact ⟨by nlinarith, by nlinarith⟩
        simp [Set.indicator_of_notMem hmem]
      rw [hfunX, integral_zero, Set.indicator_of_notMem hx]
  simp_rw [hsliceX]
  rw [integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_outer_div

/-! ### Part 2: 边界四片曲面的向外通量计算 -/

private lemma integral_odd_neg_one_one (f : ℝ → ℝ) (hodd : ∀ x : ℝ, f (-x) = -f x) :
    (∫ x in (-1 : ℝ)..1, f x) = 0 := by
  have h1 : (∫ x in (-1 : ℝ)..1, f (-x)) = ∫ x in (-1 : ℝ)..1, f x := by
    simp
  have h2 : (∫ x in (-1 : ℝ)..1, f (-x)) = -(∫ x in (-1 : ℝ)..1, f x) := by
    have hfun : (fun x : ℝ => f (-x)) = fun x : ℝ => -f x := funext hodd
    rw [hfun, intervalIntegral.integral_neg]
  linarith

private lemma intervalIntegrable_param_zero_to (b : ℝ → ℝ) (hb : Continuous b)
    (F : ℝ → ℝ → ℝ) (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    IntervalIntegrable (fun x : ℝ => ∫ u in (0 : ℝ)..(b x), F x u) volume (-1) 1 := by
  have hrew : (fun x : ℝ => ∫ u in (0 : ℝ)..(b x), F x u) =
      fun x : ℝ => ∫ t in (0 : ℝ)..1, b x * F x (b x * t) := by
    funext x
    by_cases hbx : b x = 0
    · simp [hbx]
    · rw [intervalIntegral.integral_const_mul]
      simp
  rw [hrew]
  have hcont : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..1, b x * F x (b x * t)) := by
    let G : ℝ → ℝ → ℝ := fun x t => b x * F x (b x * t)
    have hG : Continuous (Function.uncurry G) := by
      have hcomp : Continuous (fun p : ℝ × ℝ => (p.1, b p.1 * p.2)) :=
        continuous_fst.prodMk ((hb.comp continuous_fst).mul continuous_snd)
      exact (hb.comp continuous_fst).mul (hF.comp hcomp)
    rw [continuous_iff_continuousAt]
    intro x0
    let K : Set (ℝ × ℝ) := Metric.closedBall x0 1 ×ˢ Icc (0 : ℝ) 1
    have hK : IsCompact K := (isCompact_closedBall x0 1).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
    have hC0 : 0 ≤ C := by
      have hmem : (x0, (0 : ℝ)) ∈ K :=
        ⟨Metric.mem_closedBall_self (by norm_num), ⟨le_rfl, by norm_num⟩⟩
      exact (norm_nonneg _).trans (hC (x0, 0) hmem)
    have hcontIoc : ContinuousAt
        (fun x : ℝ => ∫ t in Ioc (0 : ℝ) 1, G x t) x0 := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ : ℝ => C) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun x => ?_
        have hxG : Continuous (G x) :=
          hG.comp (continuous_const.prodMk continuous_id)
        exact hxG.aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds x0 (by norm_num : (0 : ℝ) < 1)] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC (x, t) ⟨hx, ⟨ht.1.le, ht.2⟩⟩
      · exact integrableOn_const (by simp)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        have htG : Continuous (fun x : ℝ => G x t) :=
          hG.comp (continuous_id.prodMk continuous_const)
        exact htG.continuousAt
    have hEq : (fun x : ℝ => ∫ t in (0 : ℝ)..1, G x t) =
        fun x : ℝ => ∫ t in Ioc (0 : ℝ) 1, G x t := by
      funext x
      exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
    rw [hEq]
    exact hcontIoc
  exact hcont.intervalIntegrable (-1) 1

private lemma bottomCross11 (x y : ℝ) :
    cross3 (partialSecond11 bottomPatch11 x y) (partialFirst11 bottomPatch11 x y) =
      ![0, 0, -1] := by
  have h1 : partialFirst11 bottomPatch11 x y = ![1, 0, 0] := by
    funext i
    fin_cases i <;> unfold partialFirst11 bottomPatch11 <;> simp
  have h2 : partialSecond11 bottomPatch11 x y = ![0, 1, 0] := by
    funext i
    fin_cases i <;> unfold partialSecond11 bottomPatch11 <;> simp
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cross3]

private lemma bottomFlux11_eq : bottomFlux11 = 0 := by
  unfold bottomFlux11
  have hcongr :
      (∫ x in (-1 : ℝ)..1, ∫ y in (0 : ℝ)..2,
        dot3 (vecField11 (bottomPatch11 x y))
          (cross3 (partialSecond11 bottomPatch11 x y)
            (partialFirst11 bottomPatch11 x y))) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (0 : ℝ)..2, -Real.sin (x * y) := by
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [bottomCross11 x y]
    simp [bottomPatch11, vecField11, dot3]
  rw [hcongr]
  apply integral_odd_neg_one_one
  intro x
  have hfun : (fun y : ℝ => -Real.sin ((-x) * y)) = fun y : ℝ => -(-Real.sin (x * y)) := by
    funext y
    rw [neg_mul, Real.sin_neg]
  rw [hfun, intervalIntegral.integral_neg]

private lemma topCross11 (x y : ℝ) :
    cross3 (partialFirst11 topPatch11 x y) (partialSecond11 topPatch11 x y) =
      ![2 * x, 0, 1] := by
  have h1 : partialFirst11 topPatch11 x y = ![1, 0, -(2 * x)] := by
    funext i
    fin_cases i
    · unfold partialFirst11 topPatch11; simp
    · unfold partialFirst11 topPatch11; simp
    · unfold partialFirst11 topPatch11
      have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
      exact hd.deriv
  have h2 : partialSecond11 topPatch11 x y = ![0, 1, 0] := by
    funext i
    fin_cases i <;> unfold partialSecond11 topPatch11 <;> simp
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cross3]

private lemma integral_top_poly :
    (∫ x in (-1 : ℝ)..1, x ^ 2 * (1 + x ^ 2) ^ 2) = 184 / 105 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * s ^ 3 + (2 / 5 : ℝ) * s ^ 5 + (1 / 7 : ℝ) * s ^ 7)
        (x ^ 2 * (1 + x ^ 2) ^ 2) x := by
    intro x
    have h3 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * s ^ 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ) using 1
      ring
    have h5 : HasDerivAt (fun s : ℝ => (2 / 5 : ℝ) * s ^ 5) (2 * x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).const_mul (2 / 5 : ℝ) using 1
      ring
    have h7 : HasDerivAt (fun s : ℝ => (1 / 7 : ℝ) * s ^ 7) (x ^ 6) x := by
      convert (hasDerivAt_pow 7 x).const_mul (1 / 7 : ℝ) using 1
      ring
    convert (h3.add h5).add h7 using 1
    ring
  calc
    (∫ x in (-1 : ℝ)..1, x ^ 2 * (1 + x ^ 2) ^ 2)
        = ((1 / 3 : ℝ) * 1 ^ 3 + (2 / 5 : ℝ) * 1 ^ 5 + (1 / 7 : ℝ) * 1 ^ 7) -
          ((1 / 3 : ℝ) * (-1) ^ 3 + (2 / 5 : ℝ) * (-1) ^ 5 + (1 / 7 : ℝ) * (-1) ^ 7) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => (1 / 3 : ℝ) * s ^ 3 + (2 / 5 : ℝ) * s ^ 5 + (1 / 7 : ℝ) * s ^ 7)
            ?_ ?_
          · intro x _
            exact hderiv x
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = 184 / 105 := by norm_num

private lemma topFlux11_eq : topFlux11 = 184 / 105 := by
  unfold topFlux11
  have hcongr :
      (∫ x in (-1 : ℝ)..1, ∫ y in (0 : ℝ)..(2 - (1 - x ^ 2)),
        dot3 (vecField11 (topPatch11 x y))
          (cross3 (partialFirst11 topPatch11 x y)
            (partialSecond11 topPatch11 x y))) =
      ∫ x in (-1 : ℝ)..1,
        (x ^ 2 * (1 + x ^ 2) ^ 2 + ∫ y in (0 : ℝ)..(1 + x ^ 2), Real.sin (x * y)) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hlim : (2 : ℝ) - (1 - x ^ 2) = 1 + x ^ 2 := by ring
    rw [hlim]
    have hinner :
        (∫ y in (0 : ℝ)..(1 + x ^ 2),
          dot3 (vecField11 (topPatch11 x y))
            (cross3 (partialFirst11 topPatch11 x y)
              (partialSecond11 topPatch11 x y))) =
        ∫ y in (0 : ℝ)..(1 + x ^ 2), (2 * x ^ 2 * y + Real.sin (x * y)) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [topCross11 x y]
      simp [topPatch11, vecField11, dot3]
      ring
    rw [hinner]
    have hi1 : IntervalIntegrable (fun y : ℝ => 2 * x ^ 2 * y) volume 0 (1 + x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi2 : IntervalIntegrable (fun y : ℝ => Real.sin (x * y)) volume 0 (1 + x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hcongr]
  have hInt1 : IntervalIntegrable (fun x : ℝ => x ^ 2 * (1 + x ^ 2) ^ 2) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hInt2 :
      IntervalIntegrable (fun x : ℝ => ∫ y in (0 : ℝ)..(1 + x ^ 2), Real.sin (x * y))
        volume (-1) 1 :=
    intervalIntegrable_param_zero_to (fun x : ℝ => 1 + x ^ 2) (by fun_prop)
      (fun x y => Real.sin (x * y)) (by fun_prop)
  rw [intervalIntegral.integral_add hInt1 hInt2, integral_top_poly]
  have hsin0 :
      (∫ x in (-1 : ℝ)..1, ∫ y in (0 : ℝ)..(1 + x ^ 2), Real.sin (x * y)) = 0 := by
    apply integral_odd_neg_one_one
    intro x
    have hsq : 1 + (-x) ^ 2 = 1 + x ^ 2 := by ring
    rw [hsq]
    have hfun : (fun y : ℝ => Real.sin ((-x) * y)) = fun y : ℝ => -Real.sin (x * y) := by
      funext y
      rw [neg_mul, Real.sin_neg]
    rw [hfun, intervalIntegral.integral_neg]
  rw [hsin0, add_zero]

private lemma sideY0Cross11 (x z : ℝ) :
    cross3 (partialFirst11 sideY0Patch11 x z) (partialSecond11 sideY0Patch11 x z) =
      ![0, -1, 0] := by
  have h1 : partialFirst11 sideY0Patch11 x z = ![1, 0, 0] := by
    funext i
    fin_cases i <;> unfold partialFirst11 sideY0Patch11 <;> simp
  have h2 : partialSecond11 sideY0Patch11 x z = ![0, 0, 1] := by
    funext i
    fin_cases i <;> unfold partialSecond11 sideY0Patch11 <;> simp
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cross3]

private lemma slantCross11 (x z : ℝ) :
    cross3 (partialSecond11 slantPatch11 x z) (partialFirst11 slantPatch11 x z) =
      ![0, 1, 1] := by
  have h1 : partialFirst11 slantPatch11 x z = ![1, 0, 0] := by
    funext i
    fin_cases i <;> unfold partialFirst11 slantPatch11 <;> simp
  have h2 : partialSecond11 slantPatch11 x z = ![0, -1, 1] := by
    funext i
    fin_cases i
    · unfold partialSecond11 slantPatch11; simp
    · unfold partialSecond11 slantPatch11
      have hd : HasDerivAt (fun s : ℝ => 2 - s) (-1 : ℝ) z := by
        simpa using (hasDerivAt_id' z).const_sub (2 : ℝ)
      exact hd.deriv
    · unfold partialSecond11 slantPatch11; simp
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cross3]

private lemma sideY0_add_slant_eq : sideY0Flux11 + slantFlux11 = 368 / 105 := by
  have hSide :
      sideY0Flux11 =
        ∫ x in (-1 : ℝ)..1,
          ∫ z in (0 : ℝ)..(1 - x ^ 2), -Real.exp (x * z ^ 2) := by
    unfold sideY0Flux11
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [sideY0Cross11 x z]
    simp [sideY0Patch11, vecField11, dot3]
  have hSlant :
      slantFlux11 =
        ∫ x in (-1 : ℝ)..1,
          ∫ z in (0 : ℝ)..(1 - x ^ 2),
            ((2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z))) := by
    unfold slantFlux11
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [slantCross11 x z]
    simp [slantPatch11, vecField11, dot3]
  rw [hSide, hSlant]
  have hIntSide :
      IntervalIntegrable
        (fun x : ℝ => ∫ z in (0 : ℝ)..(1 - x ^ 2), -Real.exp (x * z ^ 2)) volume (-1) 1 :=
    intervalIntegrable_param_zero_to (fun x : ℝ => 1 - x ^ 2) (by fun_prop)
      (fun x z => -Real.exp (x * z ^ 2)) (by fun_prop)
  have hIntSlant :
      IntervalIntegrable
        (fun x : ℝ => ∫ z in (0 : ℝ)..(1 - x ^ 2),
          ((2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z)))) volume (-1) 1 :=
    intervalIntegrable_param_zero_to (fun x : ℝ => 1 - x ^ 2) (by fun_prop)
      (fun x z => (2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z))) (by fun_prop)
  rw [← intervalIntegral.integral_add hIntSide hIntSlant]
  have hcancel :
      (∫ x in (-1 : ℝ)..1,
        ((∫ z in (0 : ℝ)..(1 - x ^ 2), -Real.exp (x * z ^ 2)) +
         (∫ z in (0 : ℝ)..(1 - x ^ 2),
           ((2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z)))))) =
      ∫ x in (-1 : ℝ)..1,
        ((1 / 3 : ℝ) * (8 - (1 + x ^ 2) ^ 3) +
         ∫ z in (0 : ℝ)..(1 - x ^ 2), Real.sin (x * (2 - z))) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hi1 : IntervalIntegrable (fun z : ℝ => -Real.exp (x * z ^ 2))
        volume 0 (1 - x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi2 : IntervalIntegrable
        (fun z : ℝ => (2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z)))
        volume 0 (1 - x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hsimp :
        (∫ z in (0 : ℝ)..(1 - x ^ 2),
          (-Real.exp (x * z ^ 2) +
            ((2 - z) ^ 2 + Real.exp (x * z ^ 2) + Real.sin (x * (2 - z))))) =
        ∫ z in (0 : ℝ)..(1 - x ^ 2), ((2 - z) ^ 2 + Real.sin (x * (2 - z))) := by
      apply intervalIntegral.integral_congr
      intro z _
      ring
    rw [hsimp]
    have hj1 : IntervalIntegrable (fun z : ℝ => (2 - z) ^ 2) volume 0 (1 - x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    have hj2 : IntervalIntegrable (fun z : ℝ => Real.sin (x * (2 - z)))
        volume 0 (1 - x ^ 2) := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add hj1 hj2]
    congr 1
    have hscale :
        (∫ z in (0 : ℝ)..(1 - x ^ 2), (2 - z) ^ 2) =
          (2 / 3 : ℝ) * ∫ z in (0 : ℝ)..(1 - x ^ 2), (3 / 2) * (2 - z) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro z _
      ring
    rw [hscale, integral_middle_div x]
    ring
  rw [hcancel]
  have hIntA :
      IntervalIntegrable (fun x : ℝ => (1 / 3 : ℝ) * (8 - (1 + x ^ 2) ^ 3)) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hIntB :
      IntervalIntegrable
        (fun x : ℝ => ∫ z in (0 : ℝ)..(1 - x ^ 2), Real.sin (x * (2 - z))) volume (-1) 1 :=
    intervalIntegrable_param_zero_to (fun x : ℝ => 1 - x ^ 2) (by fun_prop)
      (fun x z => Real.sin (x * (2 - z))) (by fun_prop)
  rw [intervalIntegral.integral_add hIntA hIntB]
  have hB0 :
      (∫ x in (-1 : ℝ)..1, ∫ z in (0 : ℝ)..(1 - x ^ 2), Real.sin (x * (2 - z))) = 0 := by
    apply integral_odd_neg_one_one
    intro x
    have hsq : 1 - (-x) ^ 2 = 1 - x ^ 2 := by ring
    rw [hsq]
    have hfun : (fun z : ℝ => Real.sin ((-x) * (2 - z))) =
        fun z : ℝ => -Real.sin (x * (2 - z)) := by
      funext z
      rw [neg_mul, Real.sin_neg]
    rw [hfun, intervalIntegral.integral_neg]
  rw [hB0, add_zero]
  have hA :
      (∫ x in (-1 : ℝ)..1, (1 / 3 : ℝ) * (8 - (1 + x ^ 2) ^ 3)) =
        (2 / 3 : ℝ) * ∫ x in (-1 : ℝ)..1, (1 / 2) * (8 - (1 + x ^ 2) ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hA, integral_outer_div]
  norm_num

private lemma boundaryFlux11_eq : boundaryFlux11 = 184 / 35 := by
  unfold boundaryFlux11
  rw [bottomFlux11_eq, topFlux11_eq, zero_add, add_assoc, sideY0_add_slant_eq]
  norm_num

theorem p11 : p11_stmt :=
  ⟨integral_region11_divF11, boundaryFlux11_eq⟩

end

end awesome_exams.ma127.final.y2020_spring_2.p11
