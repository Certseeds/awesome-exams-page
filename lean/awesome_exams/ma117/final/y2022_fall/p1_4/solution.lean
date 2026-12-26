module

public import awesome_exams.ma117.final.y2022_fall.p1_4.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_4

open MeasureTheory Filter

public section

private lemma integrable_log_Ioo_neg_one_one :
    IntegrableOn integrand1_4A (Set.Ioo (-1 : ℝ) 1) := by
  have h : IntegrableOn Real.log (Set.Ioo (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (a := (-1 : ℝ)) (b := 1) (by norm_num)).1
      (intervalIntegral.intervalIntegrable_log' (a := (-1 : ℝ)) (b := 1))
  have heq : integrand1_4A = Real.log := by
    funext x
    exact Real.log_abs x
  rw [heq]
  exact h

private lemma integrable_B_Ioo_zero_one :
    IntegrableOn integrand1_4B (Set.Ioo (0 : ℝ) 1) := by
  have hbase_int : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
      volume (0 : ℝ) 1 := by
    have h0 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        volume (0 : ℝ) 1 := by
      simpa using intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    have hcomp := h0.comp_sub_left (1 : ℝ)
    simpa using hcomp.symm
  have hbaseI : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (a := (0 : ℝ)) (b := 1) (by norm_num)).1 hbase_int
  have hgI : IntegrableOn (fun x : ℝ => Real.exp 1 * (1 - x) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) 1) := by
    have hbaseI' : Integrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hbaseI
    exact hbaseI'.const_mul (Real.exp 1)
  have hcontB : ContinuousOn integrand1_4B (Set.Ioo (0 : ℝ) 1) := by
    unfold integrand1_4B
    apply ContinuousOn.div
    · exact Real.continuous_exp.continuousOn
    · exact Real.continuous_sqrt.comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn)
    · intro x hx
      have hxpos : 0 < 1 - x := by linarith [hx.1, hx.2]
      exact (Real.sqrt_pos.mpr hxpos).ne'
  have hmeas : AEStronglyMeasurable integrand1_4B
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hcontB.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖integrand1_4B x‖ ≤ Real.exp 1 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos : 0 < 1 - x := by linarith [hx.1, hx.2]
    have hsqrtpos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
    have hrpow : (1 - x) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - x))⁻¹ := by
      have h := Real.rpow_neg hpos.le (1 / 2 : ℝ)
      rw [← Real.sqrt_eq_rpow] at h
      exact h
    have hnonneg : 0 ≤ integrand1_4B x := by
      unfold integrand1_4B
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    unfold integrand1_4B
    rw [hrpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2.le)
      (inv_nonneg.mpr hsqrtpos.le)
  exact Integrable.mono' hgI hmeas hbound

private lemma not_integrable_C_Ioi_zero :
    ¬ IntegrableOn integrand1_4C (Set.Ioi (0 : ℝ)) := by
  have hcongr : Set.EqOn integrand1_4C (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    unfold integrand1_4C
    have hpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx0.le (2 : ℝ), Real.rpow_two]
    rw [one_div, ← hpow]
  intro hC
  apply not_integrableOn_Ioi_rpow (-2 : ℝ)
  exact (integrableOn_congr_fun hcongr measurableSet_Ioi).mp hC

private lemma integrable_D_Ioi_exp_one :
    IntegrableOn integrand1_4D (Set.Ioi (Real.exp 1)) := by
  have hG : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
  have hG' : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ))
      (Set.Ioi (Real.log (Real.exp 1))) := by
    simpa using hG
  have hcomp := (integrableOn_comp_log_Ioi (fun u : ℝ => u ^ (-2 : ℝ))
    (a := Real.exp 1) (Real.exp_pos 1)).mpr hG'
  have hcongr : Set.EqOn (fun x : ℝ => x⁻¹ • (Real.log x) ^ (-2 : ℝ))
      integrand1_4D (Set.Ioi (Real.exp 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hlogpos : 0 < Real.log x := by
      have h : (1 : ℝ) < Real.log x := by
        have h' := Real.log_lt_log (Real.exp_pos 1) hx
        simpa using h'
      exact lt_trans zero_lt_one h
    dsimp only
    unfold integrand1_4D
    have hpow : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hlogpos.le (2 : ℝ), Real.rpow_two]
    rw [hpow, smul_eq_mul]
    field_simp [hxpos.ne', hlogpos.ne']
  exact hcomp.congr_fun hcongr measurableSet_Ioi

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  exact ⟨integrable_log_Ioo_neg_one_one, integrable_B_Ioo_zero_one,
    not_integrable_C_Ioi_zero, integrable_D_Ioi_exp_one⟩

end

end awesome_exams.ma117.final.y2022_fall.p1_4
