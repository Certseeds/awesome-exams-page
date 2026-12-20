module

public import awesome_exams.ma117.final.y2021_fall.p7.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p7

open Filter MeasureTheory Set
open scoped Topology

public section

private lemma integrand7_pos (p x : ℝ) (hx : 0 < x) : 0 < integrand7 p x := by
  unfold integrand7
  exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx p)

private lemma integrand7_contOn (p : ℝ) :
    ContinuousOn (integrand7 p) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hxpos : 0 < x := hx.1
  unfold integrand7
  have h1 : ContinuousAt (fun z : ℝ => Real.exp (-z)) x := by fun_prop
  have h2 : ContinuousAt (fun z : ℝ => Real.rpow z p) x := by
    have h := Real.continuousAt_rpow_const x p (Or.inl hxpos.ne')
    simpa using h
  exact (h1.div h2 (Real.rpow_pos_of_pos hxpos p).ne').continuousWithinAt

private lemma right_tail_integrable (p : ℝ) :
    IntegrableOn (integrand7 p) (Set.Ioi (1 : ℝ)) := by
  have hcont_rpow : ContinuousOn (fun x : ℝ => Real.rpow x p) (Set.Ici (1 : ℝ)) := by
    have h := (continuousOn_id (s := Set.Ici (1 : ℝ))).rpow_const (p := p)
      (fun x hx => Or.inl (by
        have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
        change x ≠ 0
        linarith))
    simpa using h
  have hcont_inv : ContinuousOn (fun x : ℝ => (Real.rpow x p)⁻¹) (Set.Ici (1 : ℝ)) := by
    apply hcont_rpow.inv₀
    intro x hx
    exact (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp hx]) p).ne'
  have hli : LocallyIntegrableOn (fun x : ℝ => (Real.rpow x p)⁻¹) (Set.Ici (1 : ℝ)) :=
    hcont_inv.locallyIntegrableOn measurableSet_Ici
  have hlittle : (fun x : ℝ => x ^ (-p)) =o[atTop] fun x : ℝ => Real.exp ((1 / 2 : ℝ) * x) :=
    isLittleO_rpow_exp_pos_mul_atTop (-p) (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun x : ℝ => x ^ (-p)) =ᶠ[atTop] (fun x : ℝ => (Real.rpow x p)⁻¹) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.rpow_neg hx p
  have hbig : (fun x : ℝ => (Real.rpow x p)⁻¹) =O[atTop] fun x : ℝ => Real.exp ((1 / 2 : ℝ) * x) :=
    (hlittle.congr' heq (EventuallyEq.refl _ _)).isBigO
  have hci := integrableOn_exp_neg_mul_of_isBigO_exp hli hbig
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hoi_ci : IntegrableOn (fun x : ℝ => Real.exp (-1 * x) * (Real.rpow x p)⁻¹)
      (Set.Ioi (1 : ℝ)) :=
    hci.mono_set (Set.Ioi_subset_Ici_self)
  have hcongr : Set.EqOn (fun x : ℝ => Real.exp (-1 * x) * (Real.rpow x p)⁻¹)
      (integrand7 p) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    change Real.exp (-1 * x) * (Real.rpow x p)⁻¹ = integrand7 p x
    unfold integrand7
    rw [show (-1 : ℝ) * x = -x by ring, div_eq_mul_inv]
  exact hoi_ci.congr_fun hcongr measurableSet_Ioi

private lemma left_tail_integrable (p : ℝ) (hp : p < 1) :
    IntegrableOn (integrand7 p) (Set.Ioo (0 : ℝ) 1) := by
  have hpow_int : IntegrableOn (fun x : ℝ => Real.rpow x (-p)) (Set.Ioo (0 : ℝ) 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -p) (t := 1) one_pos).mpr
      (by linarith)
    simpa using h
  have hmeas_int : AEStronglyMeasurable (integrand7 p)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrand7_contOn p).aestronglyMeasurable measurableSet_Ioo
  have hdom : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖integrand7 p x‖ ≤ Real.rpow x (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxpos : 0 < x := hx.1
    have hnonneg : 0 ≤ integrand7 p x := (integrand7_pos p x hxpos).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    unfold integrand7
    rw [show Real.rpow x (-p) = (Real.rpow x p)⁻¹ from Real.rpow_neg hxpos.le p, div_eq_mul_inv]
    have hexp_le : Real.exp (-x) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
      simpa using h
    have hnonneg_inv : 0 ≤ (Real.rpow x p)⁻¹ :=
      inv_nonneg.mpr (Real.rpow_pos_of_pos hxpos p).le
    have := mul_le_mul_of_nonneg_right hexp_le hnonneg_inv
    simpa using this
  exact Integrable.mono' hpow_int hmeas_int hdom

private lemma left_tail_Ioc (p : ℝ) (hp : p < 1) :
    IntegrableOn (integrand7 p) (Set.Ioc (0 : ℝ) 1) := by
  exact (integrableOn_Ioc_iff_integrableOn_Ioo (f := integrand7 p) (a := (0 : ℝ)) (b := 1)).mpr
    (left_tail_integrable p hp)

theorem p7 : p7_stmt := by
  intro p
  constructor
  · intro h
    by_contra hp
    push Not at hp
    let c : ℝ := Real.exp (-1)
    have hcpos : 0 < c := Real.exp_pos _
    have h_oo : IntegrableOn (integrand7 p) (Set.Ioo (0 : ℝ) 1) :=
      h.mono_set (by intro x hx; exact hx.1)
    have hmeas : AEStronglyMeasurable (fun x : ℝ => c * x⁻¹)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (fun x : ℝ => c * x⁻¹) (Set.Ioo (0 : ℝ) 1) := by
        intro x hx
        exact (continuousWithinAt_const.mul
          (continuousAt_inv₀ hx.1.ne').continuousWithinAt)
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hdom : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖c * x⁻¹‖ ≤ integrand7 p x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxpos : 0 < x := hx.1
      have hxlt : x < 1 := hx.2
      have hc_nonneg : 0 ≤ c := hcpos.le
      have hxinv_nonneg : 0 ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nonneg hxinv_nonneg)]
      have hxppos : 0 < Real.rpow x p := Real.rpow_pos_of_pos hxpos p
      have hxp_le_x : Real.rpow x p ≤ x := by
        have h := Real.rpow_le_rpow_of_exponent_ge hxpos hxlt.le (by linarith : (1 : ℝ) ≤ p)
        simpa using h
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (by linarith)
      have hc_inv_eq : c * x⁻¹ = c / x := by rw [div_eq_mul_inv]
      rw [hc_inv_eq]
      unfold integrand7
      exact div_le_div₀ (Real.exp_pos _).le hexp_ge hxppos hxp_le_x
    have h_c_inv : IntegrableOn (fun x : ℝ => c * x⁻¹) (Set.Ioo (0 : ℝ) 1) :=
      Integrable.mono' h_oo hmeas hdom
    have h_inv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun x : ℝ => c⁻¹ * (c * x⁻¹)) (Set.Ioo (0 : ℝ) 1) :=
        h_c_inv.const_mul c⁻¹
      refine h1.congr_fun ?_ measurableSet_Ioo
      intro x hx
      field_simp [hcpos.ne']
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
      have hEq : (fun x : ℝ => x ^ (-1 : ℝ)) = fun x : ℝ => x⁻¹ := by
        funext x
        exact Real.rpow_neg_one x
      rw [hEq]
      exact h_inv
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) (t := 1) one_pos).mp hpow
    linarith
  · intro hp
    rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    rw [integrableOn_union]
    exact ⟨left_tail_Ioc p hp, right_tail_integrable p⟩


end

end awesome_exams.ma117.final.y2021_fall.p7
