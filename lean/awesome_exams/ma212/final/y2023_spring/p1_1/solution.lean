module

public import awesome_exams.ma212.final.y2023_spring.p1_1.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p1_1

open Filter Topology

public section

private lemma contAt_expr (b c d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun x : ℝ => b * x * Real.log x + c * x + d) x := by
  have hlog : ContinuousAt (fun x : ℝ => Real.log x) x := Real.continuousAt_log hx
  have h1 : ContinuousAt (fun x : ℝ => b * x) x := continuousAt_const.mul continuousAt_id
  have h2 : ContinuousAt (fun x : ℝ => b * x * Real.log x) x := h1.mul hlog
  have h3 : ContinuousAt (fun x : ℝ => c * x) x := continuousAt_const.mul continuousAt_id
  exact (h2.add h3).add continuousAt_const

theorem p1_1 : p1_1_stmt := by
  intro a b c d h
  obtain ⟨_, _, hcont, hbot, htop⟩ := h
  have hF1 : cdf11 a b c d 1 = a := by simp [cdf11]
  have hFe : cdf11 a b c d (Real.exp 1) = d := by
    have hnot : ¬ Real.exp 1 ≤ 1 := by
      have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith
    simp [cdf11, hnot]
  have hbot_inv : Tendsto (cdf11 a b c d) atBot (𝓝 a) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Iic_mem_atBot (1 : ℝ)] with x hx
    have hx' : x ≤ 1 := hx
    simp [cdf11, hx']
  have ha : a = 0 := tendsto_nhds_unique hbot_inv hbot
  have htop_inv : Tendsto (cdf11 a b c d) atTop (𝓝 d) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ici_mem_atTop (Real.exp 1)] with x hx
    have hx' : Real.exp 1 ≤ x := hx
    have hx1 : ¬ x ≤ 1 := by
      have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith
    have hxe : ¬ x < Real.exp 1 := not_lt.mpr hx'
    simp [cdf11, hx1, hxe]
  have hd : d = 1 := tendsto_nhds_unique htop_inv htop
  -- continuity at 1
  have hlim_right : Tendsto (cdf11 a b c d) (𝓝[>] (1 : ℝ)) (𝓝 (c + d)) := by
    have hcExpr : Tendsto (fun x : ℝ => b * x * Real.log x + c * x + d)
        (𝓝[>] (1 : ℝ)) (𝓝 (c + d)) := by
      have hcontAt := contAt_expr b c d (x := (1 : ℝ)) one_ne_zero
      have h := hcontAt.tendsto.mono_left (nhdsWithin_le_nhds :
        𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      have hval : b * 1 * Real.log 1 + c * 1 + d = c + d := by simp
      rwa [hval] at h
    refine Filter.Tendsto.congr' ?_ hcExpr
    have hev : ∀ᶠ x in 𝓝[>] (1 : ℝ), x < Real.exp 1 :=
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by linarith [Real.one_lt_exp_iff.mpr one_pos]))
    filter_upwards [self_mem_nhdsWithin, hev] with x hx1 hxe
    have hx1' : (1 : ℝ) < x := hx1
    have hnot : ¬ x ≤ 1 := not_le.mpr hx1'
    simp [cdf11, hnot, hxe]
  have hcont1 : Tendsto (cdf11 a b c d) (𝓝[>] (1 : ℝ)) (𝓝 (cdf11 a b c d 1)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hc : c = -1 := by
    have h1 : cdf11 a b c d 1 = c + d := tendsto_nhds_unique hcont1 hlim_right
    rw [hF1, ha, hd] at h1
    linarith
  -- continuity at e
  have hlim_left : Tendsto (cdf11 a b c d) (𝓝[<] (Real.exp 1))
      (𝓝 (b * Real.exp 1 + c * Real.exp 1 + d)) := by
    have hcExpr : Tendsto (fun x : ℝ => b * x * Real.log x + c * x + d)
        (𝓝[<] (Real.exp 1)) (𝓝 (b * Real.exp 1 + c * Real.exp 1 + d)) := by
      have hcontAt := contAt_expr b c d (x := Real.exp 1) (Real.exp_pos 1).ne'
      have h := hcontAt.tendsto.mono_left (nhdsWithin_le_nhds :
        𝓝[<] (Real.exp 1) ≤ 𝓝 (Real.exp 1))
      have hval : b * Real.exp 1 * Real.log (Real.exp 1) + c * Real.exp 1 + d =
          b * Real.exp 1 + c * Real.exp 1 + d := by
        rw [Real.log_exp]; ring
      rwa [hval] at h
    refine Filter.Tendsto.congr' ?_ hcExpr
    have hev1 : ∀ᶠ x in 𝓝 (Real.exp 1), (1 : ℝ) < x :=
      eventually_gt_nhds (Real.one_lt_exp_iff.mpr one_pos)
    have hev : ∀ᶠ x in 𝓝[<] (Real.exp 1), (1 : ℝ) < x :=
      eventually_nhdsWithin_of_eventually_nhds hev1
    filter_upwards [self_mem_nhdsWithin, hev] with x hxE hx1
    have hxE' : x < Real.exp 1 := hxE
    have hx1' : (1 : ℝ) < x := hx1
    have hnot : ¬ x ≤ 1 := not_le.mpr hx1'
    simp [cdf11, hnot, hxE']
  have hcontE : Tendsto (cdf11 a b c d) (𝓝[<] (Real.exp 1))
      (𝓝 (cdf11 a b c d (Real.exp 1))) :=
    (hcont.tendsto (Real.exp 1)).mono_left nhdsWithin_le_nhds
  have hb : b = 1 := by
    have h1 : cdf11 a b c d (Real.exp 1) = b * Real.exp 1 + c * Real.exp 1 + d :=
      tendsto_nhds_unique hcontE hlim_left
    rw [hFe] at h1
    have h2 : (b + c) * Real.exp 1 = 0 := by linarith
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hbc : b + c = 0 := (mul_eq_zero.mp h2).resolve_right he
    linarith
  exact ⟨ha, hb, hc, hd⟩

end

end awesome_exams.ma212.final.y2023_spring.p1_1
