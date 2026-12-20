module

public import awesome_exams.ma117.final.y2022_fall.p1_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_2

open Filter
open scoped Topology

public section

private lemma tendsto_denom_inv_right_pi_div_two :
    Tendsto (fun x : ℝ => (|x| * (x - Real.pi / 2) ^ 4)⁻¹)
      (𝓝[>] (Real.pi / 2)) atTop := by
  have hD : Tendsto (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4)
      (𝓝[>] (Real.pi / 2)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4) := by
      fun_prop
    have ht := hc.continuousAt (x := Real.pi / 2) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (Real.pi / 2)))
    have hval : |Real.pi / 2| * (Real.pi / 2 - Real.pi / 2) ^ 4 = 0 := by
      norm_num
    simpa [hval] using ht
  have hev : ∀ᶠ x in 𝓝[>] (Real.pi / 2), 0 < |x| * (x - Real.pi / 2) ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpi : Real.pi / 2 < x := hx
    have hxpos : 0 < x := by linarith [Real.pi_pos]
    have hsub : x - Real.pi / 2 ≠ 0 := by linarith
    have hxabs : 0 < |x| := abs_pos.mpr hxpos.ne'
    have hpow : 0 < (x - Real.pi / 2) ^ 4 := by
      have h2 : 0 < (x - Real.pi / 2) ^ 2 := sq_pos_of_ne_zero hsub
      rw [show (x - Real.pi / 2) ^ 4 = ((x - Real.pi / 2) ^ 2) ^ 2 by ring]
      exact pow_pos h2 2
    exact mul_pos hxabs hpow
  have hDgt : Tendsto (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4)
      (𝓝[>] (Real.pi / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD hev
  exact hDgt.inv_tendsto_nhdsGT_zero

private lemma tendsto_denom_inv_left_pi_div_two :
    Tendsto (fun x : ℝ => (|x| * (x - Real.pi / 2) ^ 4)⁻¹)
      (𝓝[<] (Real.pi / 2)) atTop := by
  have hD : Tendsto (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4)
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4) := by
      fun_prop
    have ht := hc.continuousAt (x := Real.pi / 2) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
    have hval : |Real.pi / 2| * (Real.pi / 2 - Real.pi / 2) ^ 4 = 0 := by
      norm_num
    simpa [hval] using ht
  have hev : ∀ᶠ x in 𝓝[<] (Real.pi / 2), 0 < |x| * (x - Real.pi / 2) ^ 4 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)]
      with x hx
    have hxpi : x < Real.pi / 2 := hx.2
    have hxpos : 0 < x := hx.1
    have hsub : x - Real.pi / 2 ≠ 0 := by linarith
    have hxabs : 0 < |x| := abs_pos.mpr hxpos.ne'
    have hpow : 0 < (x - Real.pi / 2) ^ 4 := by
      have h2 : 0 < (x - Real.pi / 2) ^ 2 := sq_pos_of_ne_zero hsub
      rw [show (x - Real.pi / 2) ^ 4 = ((x - Real.pi / 2) ^ 2) ^ 2 by ring]
      exact pow_pos h2 2
    exact mul_pos hxabs hpow
  have hDgt : Tendsto (fun x : ℝ => |x| * (x - Real.pi / 2) ^ 4)
      (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD hev
  exact hDgt.inv_tendsto_nhdsGT_zero

private lemma tendsto_tan_right_pi_div_two :
    Tendsto Real.tan (𝓝[>] (Real.pi / 2)) atBot := by
  have hmap : Tendsto (fun x : ℝ => Real.pi - x) (𝓝[>] (Real.pi / 2))
      (𝓝[<] (Real.pi / 2)) := by
    have hbase : Tendsto (fun x : ℝ => Real.pi - x) (𝓝[>] (Real.pi / 2))
        (𝓝 (Real.pi / 2)) := by
      have hc : Continuous (fun x : ℝ => Real.pi - x) := by fun_prop
      have ht := hc.continuousAt (x := Real.pi / 2) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (Real.pi / 2)))
      have hval : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      simpa [hval] using ht
    have hev : ∀ᶠ x in 𝓝[>] (Real.pi / 2), Real.pi - x ∈ Set.Iio (Real.pi / 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxpi : Real.pi / 2 < x := hx
      change Real.pi - x < Real.pi / 2
      linarith
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase hev
  have htan := Real.tendsto_tan_pi_div_two.comp hmap
  have htan' : Tendsto (fun x : ℝ => -Real.tan x) (𝓝[>] (Real.pi / 2)) atTop := by
    refine htan.congr' ?_
    apply Eventually.of_forall
    intro x
    simp [Real.tan_pi_sub]
  have hneg := tendsto_neg_atTop_atBot.comp htan'
  simpa [Function.comp_def] using hneg

private lemma tendsto_g_at_zero :
    Tendsto (fun x : ℝ => 1 / (x - Real.pi / 2) ^ 4) (𝓝 0)
      (𝓝 (16 / Real.pi ^ 4)) := by
  have hden : (0 - Real.pi / 2) ^ 4 ≠ 0 := by
    apply pow_ne_zero 4
    linarith [Real.pi_pos]
  have hcont : ContinuousAt (fun x : ℝ => 1 / (x - Real.pi / 2) ^ 4) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ hden
    exact ((continuous_id.sub continuous_const).pow 4).continuousAt
  have hval : ((-(Real.pi / 2)) ^ 4)⁻¹ = 16 / Real.pi ^ 4 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : (-(Real.pi / 2)) ^ 4 = Real.pi ^ 4 / 16 := by
      field_simp [hpi]
      ring
    rw [h2]
    field_simp [hpi]
  simpa [hval] using hcont.tendsto

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  have hg_gt : Tendsto (fun x : ℝ => 1 / (x - Real.pi / 2) ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (16 / Real.pi ^ 4)) :=
    tendsto_g_at_zero.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hg_lt : Tendsto (fun x : ℝ => 1 / (x - Real.pi / 2) ^ 4)
      (𝓝[<] (0 : ℝ)) (𝓝 (16 / Real.pi ^ 4)) :=
    tendsto_g_at_zero.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  have hT_gt : Tendsto (fun x : ℝ => Real.tan x / x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_tan_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 (by intro x hx; exact ne_of_gt hx))
  have hT_lt : Tendsto (fun x : ℝ => Real.tan x / x)
      (𝓝[<] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_tan_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 (by intro x hx; exact ne_of_lt hx))
  have hright0 : Tendsto f1_2 (𝓝[>] (0 : ℝ)) (𝓝 (16 / Real.pi ^ 4)) := by
    have hmul := hT_gt.mul hg_gt
    have hev : f1_2 =ᶠ[𝓝[>] (0 : ℝ)]
        (fun x : ℝ => (Real.tan x / x) * (1 / (x - Real.pi / 2) ^ 4)) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
          (Iio_mem_nhds (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2))] with x hx hxsmall
      have hxpos : 0 < x := hx
      have hxsmall' : x < Real.pi / 2 := hxsmall
      have hsub : x - Real.pi / 2 ≠ 0 := by linarith
      unfold f1_2
      rw [abs_of_pos hxpos]
      field_simp [hxpos.ne', pow_ne_zero 4 hsub]
    have hmul' := hmul.congr' hev.symm
    simpa using hmul'
  have hleft0 : Tendsto f1_2 (𝓝[<] (0 : ℝ)) (𝓝 (-(16 / Real.pi ^ 4))) := by
    have hmul := hT_lt.mul hg_lt
    have hneg := hmul.neg
    have hev : f1_2 =ᶠ[𝓝[<] (0 : ℝ)]
        (fun x : ℝ => -((Real.tan x / x) * (1 / (x - Real.pi / 2) ^ 4))) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxneg : x < 0 := hx
      have hsub : x - Real.pi / 2 ≠ 0 := by linarith [Real.pi_pos]
      unfold f1_2
      rw [abs_of_neg hxneg]
      field_simp [hxneg.ne', pow_ne_zero 4 hsub]
    have hneg' := hneg.congr' hev.symm
    simpa using hneg'
  have hleftpi : Tendsto f1_2 (𝓝[<] (Real.pi / 2)) atTop := by
    have hmul := Real.tendsto_tan_pi_div_two.atTop_mul_atTop₀
      tendsto_denom_inv_left_pi_div_two
    have hev : f1_2 =ᶠ[𝓝[<] (Real.pi / 2)]
        (fun x : ℝ => Real.tan x * (|x| * (x - Real.pi / 2) ^ 4)⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      unfold f1_2
      rw [div_eq_mul_inv]
    exact hmul.congr' hev.symm
  have hrightpi : Tendsto f1_2 (𝓝[>] (Real.pi / 2)) atBot := by
    have hmul := tendsto_tan_right_pi_div_two.atBot_mul_atTop₀
      tendsto_denom_inv_right_pi_div_two
    have hev : f1_2 =ᶠ[𝓝[>] (Real.pi / 2)]
        (fun x : ℝ => Real.tan x * (|x| * (x - Real.pi / 2) ^ 4)⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      unfold f1_2
      rw [div_eq_mul_inv]
    exact hmul.congr' hev.symm
  have hpos : (0 : ℝ) < 16 / Real.pi ^ 4 := by
    have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
    positivity
  have hne : -(16 / Real.pi ^ 4) ≠ 16 / Real.pi ^ 4 := by linarith
  have hjump : IsJumpDiscontinuityAt1_2 f1_2 0 :=
    ⟨-(16 / Real.pi ^ 4), 16 / Real.pi ^ 4, hne, hleft0, hright0⟩
  have hinf : IsInfiniteDiscontinuityAt1_2 f1_2 (Real.pi / 2) :=
    Or.inl hleftpi
  exact ⟨hjump, hinf, hleft0, hright0, hleftpi, hrightpi⟩

end

end awesome_exams.ma117.final.y2022_fall.p1_2
