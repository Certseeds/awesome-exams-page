module

public import awesome_exams.ma117.midterm.y2025_fall.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p8

public section

private abbrev P (k : ℝ) (x : ℝ) : ℝ :=
  x ^ 5 - 5 * x + k

private lemma P8_iff (k x : ℝ) : P8 k x ↔ P k x = 0 := by
  unfold P8 P
  rfl

private lemma P_neg_one (k : ℝ) : P k (-1) = k + 4 := by
  unfold P
  ring

private lemma P_one (k : ℝ) : P k 1 = k - 4 := by
  unfold P
  ring

private lemma P_neg_six (k : ℝ) : P k (-6) = -7746 + k := by
  unfold P
  ring

private lemma P_six (k : ℝ) : P k 6 = 7746 + k := by
  unfold P
  ring

private lemma hasDerivAt_P (k x : ℝ) :
    HasDerivAt (P k) (5 * x ^ 4 - 5) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  have hlin : HasDerivAt (fun y : ℝ => -5 * y) (-5) x := by
    simpa using (hasDerivAt_id' x).const_mul (-5)
  have h0 := hpow.add hlin
  have hfun0 : ((fun y : ℝ => y ^ 5) + fun y : ℝ => -5 * y) =
      fun y : ℝ => y ^ 5 + (-5) * y := by
    funext y
    simp [Pi.add_apply]
  rw [hfun0] at h0
  have h1 := h0.add_const k
  have hfunP : (fun y : ℝ => y ^ 5 + (-5) * y + k) = P k := by
    funext y
    unfold P
    ring
  rw [hfunP] at h1
  have hdeq : (5 * x ^ 4 + (-5) : ℝ) = 5 * x ^ 4 - 5 := by ring
  rw [hdeq] at h1
  exact h1

private lemma deriv_P (k x : ℝ) : deriv (P k) x = 5 * x ^ 4 - 5 :=
  (hasDerivAt_P k x).deriv

private lemma critical_point (k x : ℝ) (h : deriv (P k) x = 0) :
    x = 1 ∨ x = -1 := by
  rw [deriv_P] at h
  have h4 : x ^ 4 = 1 := by linarith
  have hx2 : x ^ 2 = 1 := by
    have hprod : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by
      have hfac : (x ^ 2 - 1) * (x ^ 2 + 1) = x ^ 4 - 1 := by ring
      rw [hfac, h4]
      ring
    rcases mul_eq_zero.mp hprod with h1 | h1
    · linarith
    · exfalso
      have hnonneg : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
      linarith
  have hprod2 : (x - 1) * (x + 1) = 0 := by
    have hfac : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
    rw [hfac, hx2]
    ring
  rcases mul_eq_zero.mp hprod2 with h1 | h1
  · left
    linarith
  · right
    linarith

private lemma continuous_P (k : ℝ) : Continuous (P k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_P k x).continuousAt

theorem p8 : p8_stmt := by
  intro k
  constructor
  · rintro ⟨a, b, c, hab, hbc, ha, hb, hc⟩
    have haeq : P k a = 0 := (P8_iff k a).mp ha
    have hbeq : P k b = 0 := (P8_iff k b).mp hb
    have hceq : P k c = 0 := (P8_iff k c).mp hc
    obtain ⟨ξ1, hξ1_mem, hξ1_deriv⟩ := exists_deriv_eq_zero (f := P k) hab
      (continuous_P k).continuousOn (by rw [haeq, hbeq])
    obtain ⟨ξ2, hξ2_mem, hξ2_deriv⟩ := exists_deriv_eq_zero (f := P k) hbc
      (continuous_P k).continuousOn (by rw [hbeq, hceq])
    have hξ1crit : ξ1 = 1 ∨ ξ1 = -1 := critical_point k ξ1 hξ1_deriv
    have hξ2crit : ξ2 = 1 ∨ ξ2 = -1 := critical_point k ξ2 hξ2_deriv
    have hξ12 : ξ1 < ξ2 := by
      have h1 : ξ1 < b := hξ1_mem.2
      have h2 : b < ξ2 := hξ2_mem.1
      linarith
    have hcrit_pair : ξ1 = -1 ∧ ξ2 = 1 := by
      rcases hξ1crit with h1 | h1 <;> rcases hξ2crit with h2 | h2
      · exfalso
        linarith
      · exfalso
        linarith
      · exact ⟨h1, h2⟩
      · exfalso
        linarith
    obtain ⟨hξ1_eq, hξ2_eq⟩ := hcrit_pair
    have ha_lt : a < -1 := by
      have h : a < ξ1 := hξ1_mem.1
      linarith
    have hneg1_lt_b : (-1 : ℝ) < b := by
      have h : ξ1 < b := hξ1_mem.2
      linarith
    have hb_lt_one : b < 1 := by
      have h : b < ξ2 := hξ2_mem.1
      linarith
    have hmono : StrictMonoOn (P k) (Set.Iic (-1 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic (-1 : ℝ))
        (continuous_P k).continuousOn ?_
      intro x hx
      rw [interior_Iic] at hx
      have hxlt : x < -1 := hx
      rw [deriv_P]
      have hx2 : 1 < x ^ 2 := by
        have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
        have hpos : 0 < (x - 1) * (x + 1) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      have hx4 : 1 < x ^ 4 := by
        have hsq : (1 : ℝ) ^ 2 < (x ^ 2) ^ 2 :=
          (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg x)).mpr hx2
        have heq : x ^ 4 = (x ^ 2) ^ 2 := by ring
        rw [heq]
        simpa using hsq
      linarith
    have hka_lt : P k a < P k (-1) :=
      hmono (by simp; linarith) (by simp) ha_lt
    have hk_gt : -4 < k := by
      rw [haeq, P_neg_one] at hka_lt
      linarith
    have hanti : StrictAntiOn (P k) (Set.Icc (-1 : ℝ) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (-1 : ℝ) 1)
        (continuous_P k).continuousOn ?_
      intro x hx
      rw [interior_Icc] at hx
      have hxm1 : (-1 : ℝ) < x := hx.1
      have hx1lt : x < 1 := hx.2
      rw [deriv_P]
      have hx2 : x ^ 2 < 1 := by
        have hfac : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
        have hpos : 0 < (1 - x) * (1 + x) :=
          mul_pos (by linarith) (by linarith)
        linarith
      have hx4 : x ^ 4 < 1 := by
        have hsq : (x ^ 2) ^ 2 < (1 : ℝ) ^ 2 :=
          (sq_lt_sq₀ (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx2
        have heq : x ^ 4 = (x ^ 2) ^ 2 := by ring
        rw [heq]
        simpa using hsq
      linarith
    have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> norm_num
    have hk_lt : k < 4 := by
      have hb_lt : P k 1 < P k b := hanti hb_mem h1_mem hb_lt_one
      rw [P_one, hbeq] at hb_lt
      linarith
    exact ⟨hk_gt, hk_lt⟩
  · rintro ⟨hk1, hk2⟩
    have hmem_left : (0 : ℝ) ∈ Set.Ioo (P k (-6)) (P k (-1)) := by
      rw [P_neg_six, P_neg_one]
      constructor <;> linarith
    obtain ⟨a, ha_mem, ha0⟩ := intermediate_value_Ioo
      (by norm_num : (-6 : ℝ) ≤ -1) (continuous_P k).continuousOn hmem_left
    have hmem_mid : (0 : ℝ) ∈ Set.Ioo (P k 1) (P k (-1)) := by
      rw [P_one, P_neg_one]
      constructor <;> linarith
    obtain ⟨b, hb_mem, hb0⟩ := intermediate_value_Ioo'
      (by norm_num : (-1 : ℝ) ≤ 1) (continuous_P k).continuousOn hmem_mid
    have hmem_right : (0 : ℝ) ∈ Set.Ioo (P k 1) (P k 6) := by
      rw [P_one, P_six]
      constructor <;> linarith
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Ioo
      (by norm_num : (1 : ℝ) ≤ 6) (continuous_P k).continuousOn hmem_right
    have ha_lt_b : a < b := by
      have h1 : a < -1 := ha_mem.2
      have h2 : -1 < b := hb_mem.1
      linarith
    have hb_lt_c : b < c := by
      have h1 : b < 1 := hb_mem.2
      have h2 : 1 < c := hc_mem.1
      linarith
    refine ⟨a, b, c, ha_lt_b, hb_lt_c, ?_, ?_, ?_⟩
    · exact (P8_iff k a).mpr ha0
    · exact (P8_iff k b).mpr hb0
    · exact (P8_iff k c).mpr hc0

end

end awesome_exams.ma117.midterm.y2025_fall.p8
