module

public import awesome_exams.ma127.midterm.y2021_spring.p2_3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.CategoryTheory.Category.Init
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_3

@[expose] public section

open Filter MeasureTheory
open scoped Topology

private lemma tan_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.tan x ≤ x + x ^ 2 := by
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    linarith
  have hsinb := Real.sin_bound hxabs
  have hcosb := Real.cos_bound hxabs
  rw [abs_of_nonneg hx0] at hsinb hcosb
  have hsin_le : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100 := by
    have := (abs_le.mp hsinb).2
    linarith
  have hcos_ge : 1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ Real.cos x := by
    have := (abs_le.mp hcosb).1
    linarith
  have hcos_pos : 0 < Real.cos x := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx4 : x ^ 4 ≤ 1 / 16 := by nlinarith
    nlinarith
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
  have hmul : (x + x ^ 2) * (1 - x ^ 2 / 2 - x ^ 4 * (5 / 96)) ≤
      (x + x ^ 2) * Real.cos x := by
    apply mul_le_mul_of_nonneg_left hcos_ge
    positivity
  have hgoal : Real.sin x ≤ (x + x ^ 2) * (1 - x ^ 2 / 2 - x ^ 4 * (5 / 96)) := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx4 : x ^ 4 ≤ 1 / 16 := by nlinarith
    have hx5 : x ^ 5 ≤ 1 / 32 := by nlinarith
    have hx6 : x ^ 6 ≤ 1 / 64 := by nlinarith
    nlinarith [hsin_le]
  linarith

private lemma log_one_sub_upper {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    Real.log (1 - x) ≤ -x := by
  have h1 : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos h1
  linarith

private lemma log_one_sub_lower {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hinv : 0 < 1 / (1 - x) := div_pos one_pos h1
  have hlog := Real.log_le_sub_one_of_pos hinv
  have hrewrite : Real.log (1 / (1 - x)) = -Real.log (1 - x) := by
    rw [one_div, Real.log_inv]
  rw [hrewrite] at hlog
  have hx2 : x / (1 - x) = x + x ^ 2 / (1 - x) := by
    field_simp [h1.ne']
    ring
  have hbound : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg x, hx]
  have hsimp : (1 : ℝ) / (1 - x) - 1 = x / (1 - x) := by
    field_simp [h1.ne']
    ring
  rw [hsimp] at hlog
  have hle : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [hx2]
    linarith
  linarith

private lemma term_sub_bound {k x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    |Real.tan x - k * Real.log (1 - x) - (1 + k) * x| ≤ (1 + 2 * |k|) * x ^ 2 := by
  have hxi : x < Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have hA1 : Real.tan x - x ≤ x ^ 2 := by linarith [tan_le_add_sq hx0.le hx]
  have hB0 : Real.log (1 - x) + x ≤ 0 := by linarith [log_one_sub_upper hx0 hx]
  have hB1 : -2 * x ^ 2 ≤ Real.log (1 - x) + x := by linarith [log_one_sub_lower hx0 hx]
  have hAabs : |Real.tan x - x| ≤ x ^ 2 := by
    apply abs_le.mpr
    constructor
    · linarith [Real.le_tan hx0.le hxi]
    · exact hA1
  have hBabs : |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hident : Real.tan x - k * Real.log (1 - x) - (1 + k) * x =
      (Real.tan x - x) - k * (Real.log (1 - x) + x) := by ring
  rw [hident]
  calc |(Real.tan x - x) - k * (Real.log (1 - x) + x)|
      ≤ |Real.tan x - x| + |k * (Real.log (1 - x) + x)| := abs_sub _ _
    _ = |Real.tan x - x| + |k| * |Real.log (1 - x) + x| := by rw [abs_mul]
    _ ≤ x ^ 2 + |k| * (2 * x ^ 2) := by gcongr
    _ = (1 + 2 * |k|) * x ^ 2 := by ring

private lemma x_le_half (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2) (by norm_num : (0 : ℝ) < 2)]
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (2 : ℕ) ≤ n + 2 := Nat.le_add_left 2 n
    exact_mod_cast this
  linarith [h2]

private lemma sq_one_div (n : ℕ) :
    (1 / ((n : ℝ) + 2)) ^ 2 = 1 / ((n : ℝ) + 2) ^ 2 := by
  field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]

private lemma term23_sub_bound (k : ℝ) (n : ℕ) :
    |term23 k n - (1 + k) / ((n : ℝ) + 2)| ≤
      (1 + 2 * |k|) / ((n : ℝ) + 2) ^ 2 := by
  have hxpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hxle := x_le_half n
  have h := term_sub_bound (k := k) hxpos hxle
  have hterm : term23 k n =
      Real.tan (1 / ((n : ℝ) + 2)) - k * Real.log (1 - 1 / ((n : ℝ) + 2)) := by
    simp [term23]
  have hmul : (1 + k) / ((n : ℝ) + 2) = (1 + k) * (1 / ((n : ℝ) + 2)) := by ring
  have hsq := sq_one_div n
  have hC : (1 + 2 * |k|) / ((n : ℝ) + 2) ^ 2 =
      (1 + 2 * |k|) * (1 / ((n : ℝ) + 2)) ^ 2 := by
    field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
  rw [hterm, hmul, hC]
  exact h

private lemma term_neg_one_abs_le (n : ℕ) :
    |term23 (-1) n| ≤ 2 / ((n : ℝ) + 2) ^ 2 := by
  have hxpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hxle := x_le_half n
  have hxpi : 1 / ((n : ℝ) + 2) < Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have hterm : term23 (-1) n =
      Real.tan (1 / ((n : ℝ) + 2)) + Real.log (1 - 1 / ((n : ℝ) + 2)) := by
    simp [term23]
  have htan_lo : 1 / ((n : ℝ) + 2) ≤ Real.tan (1 / ((n : ℝ) + 2)) :=
    Real.le_tan hxpos.le hxpi
  have htan_hi : Real.tan (1 / ((n : ℝ) + 2)) ≤
      1 / ((n : ℝ) + 2) + (1 / ((n : ℝ) + 2)) ^ 2 :=
    tan_le_add_sq hxpos.le hxle
  have hlog_lo := log_one_sub_lower hxpos hxle
  have hlog_hi := log_one_sub_upper hxpos hxle
  rw [hterm]
  have hx2 : 0 ≤ (1 / ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
  have hlo : -(2 * (1 / ((n : ℝ) + 2)) ^ 2) ≤
      Real.tan (1 / ((n : ℝ) + 2)) + Real.log (1 - 1 / ((n : ℝ) + 2)) := by
    linarith
  have hhi : Real.tan (1 / ((n : ℝ) + 2)) + Real.log (1 - 1 / ((n : ℝ) + 2)) ≤
      2 * (1 / ((n : ℝ) + 2)) ^ 2 := by
    linarith
  have hD2eq : 2 * (1 / ((n : ℝ) + 2)) ^ 2 = 2 / ((n : ℝ) + 2) ^ 2 := by
    rw [sq_one_div n]
    ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← hD2eq]
    exact hlo
  · rw [← hD2eq]
    exact hhi

private lemma term_neg_one_summable : Summable (fun n : ℕ => term23 (-1) n) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
    have hs := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr h
    simpa [Nat.cast_add] using hs
  have hg : Summable (fun n : ℕ => 2 / ((n : ℝ) + 2) ^ 2) := by
    have h := hbase.mul_left 2
    refine h.congr (fun n => ?_)
    simp [Nat.cast_add]
    ring
  have hnorm : Summable (fun n : ℕ => ‖term23 (-1) n‖) := by
    refine Summable.of_norm_bounded hg (fun n => ?_)
    simpa [Real.norm_eq_abs] using term_neg_one_abs_le n
  exact Summable.of_norm hnorm

private lemma x_n_tendsto_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  exact Filter.Tendsto.const_div_atTop hden (1 : ℝ)

theorem p2_3 : p2_3_stmt := by
  intro k
  constructor
  · intro hsumm
    by_contra hk
    have hS : 1 + k ≠ 0 := by intro h; apply hk; linarith
    let C : ℝ := 1 + 2 * |k|
    have hCpos : 0 < C := by dsimp [C]; positivity
    have hDpos : 0 < |1 + k| / (2 * C) := by positivity
    have hevD : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 2) < |1 + k| / (2 * C) :=
      x_n_tendsto_zero.eventually (Iio_mem_nhds hDpos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevD
    have hlower : ∀ n : ℕ, N ≤ n →
        |1 + k| / 2 * (1 / ((n : ℝ) + 2)) ≤ |term23 k n| := by
      intro n hn
      have hxpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      have hxlt : (1 : ℝ) / ((n : ℝ) + 2) < |1 + k| / (2 * C) := hN n hn
      have hCx : C * (1 / ((n : ℝ) + 2)) < |1 + k| / 2 := by
        have hm := mul_lt_mul_of_pos_left hxlt hCpos
        have hCne : C ≠ 0 := hCpos.ne'
        have hsimp : C * (|1 + k| / (2 * C)) = |1 + k| / 2 := by
          field_simp [hCne]
        rwa [hsimp] at hm
      have hb := term23_sub_bound k n
      have htri : |(1 + k) * (1 / ((n : ℝ) + 2))| ≤
          |term23 k n| + |term23 k n - (1 + k) * (1 / ((n : ℝ) + 2))| := by
        have h := abs_sub (term23 k n) (term23 k n - (1 + k) * (1 / ((n : ℝ) + 2)))
        have heq : term23 k n - (term23 k n - (1 + k) * (1 / ((n : ℝ) + 2))) =
            (1 + k) * (1 / ((n : ℝ) + 2)) := by ring
        rwa [heq] at h
      have hSx : |(1 + k) * (1 / ((n : ℝ) + 2))| = |1 + k| * (1 / ((n : ℝ) + 2)) := by
        rw [abs_mul, abs_of_pos hxpos]
      have hbound2 : |term23 k n - (1 + k) * (1 / ((n : ℝ) + 2))| ≤
          (C * (1 / ((n : ℝ) + 2))) * (1 / ((n : ℝ) + 2)) := by
        have hCsq : C * (1 / ((n : ℝ) + 2)) ^ 2 =
            (C * (1 / ((n : ℝ) + 2))) * (1 / ((n : ℝ) + 2)) := by ring
        have hb' : |term23 k n - (1 + k) * (1 / ((n : ℝ) + 2))| ≤
            C * (1 / ((n : ℝ) + 2)) ^ 2 := by
          have hCeq : C / ((n : ℝ) + 2) ^ 2 =
              C * (1 / ((n : ℝ) + 2)) ^ 2 := by
            field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
          have hb2 := term23_sub_bound k n
          have hmul : (1 + k) / ((n : ℝ) + 2) = (1 + k) * (1 / ((n : ℝ) + 2)) := by ring
          rw [hmul, hCeq] at hb2
          simpa [C] using hb2
        rw [hCsq] at hb'
        exact hb'
      have hfinal : |1 + k| * (1 / ((n : ℝ) + 2)) -
          (C * (1 / ((n : ℝ) + 2))) * (1 / ((n : ℝ) + 2)) ≤ |term23 k n| := by
        linarith [htri, hSx, hbound2]
      have hlow2 : |1 + k| / 2 * (1 / ((n : ℝ) + 2)) ≤
          |1 + k| * (1 / ((n : ℝ) + 2)) -
            (C * (1 / ((n : ℝ) + 2))) * (1 / ((n : ℝ) + 2)) := by
        nlinarith [hCx, hxpos]
      linarith
    have hsumm_abs : Summable (fun n : ℕ => |term23 k n|) := hsumm.abs
    have hshift : Summable (fun n : ℕ => |term23 k (n + N)|) :=
      (summable_nat_add_iff N).mpr hsumm_abs
    have hcomp : Summable (fun n : ℕ => (|1 + k| / 2) / (((n + N : ℕ) : ℝ) + 2)) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hshift
      · exact div_nonneg (by positivity) (by positivity)
      · have h := hlower (n + N) (Nat.le_add_left N n)
        have hrewrite : (|1 + k| / 2) / (((n + N : ℕ) : ℝ) + 2) =
            |1 + k| / 2 * (1 / (((n + N : ℕ) : ℝ) + 2)) := by
          rw [div_eq_mul_inv, one_div]
        rw [hrewrite]
        exact h
    have hcomp2 : Summable (fun n : ℕ => (|1 + k| / 2) / ((n + (N + 2) : ℕ) : ℝ)) := by
      refine hcomp.congr (fun n => ?_)
      congr 1
      push_cast
      ring
    have hshift2 : Summable (fun n : ℕ => (|1 + k| / 2) / (n : ℝ)) :=
      (summable_nat_add_iff (N + 2) (f := fun n : ℕ => (|1 + k| / 2) / (n : ℝ))).mp hcomp2
    have hharmonic : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      have hcne : |1 + k| / 2 ≠ 0 := by positivity
      have h := hshift2.mul_left ((|1 + k| / 2)⁻¹)
      have hfun : (fun n : ℕ => (|1 + k| / 2)⁻¹ * ((|1 + k| / 2) / (n : ℝ))) =
          fun n : ℕ => (1 : ℝ) / (n : ℝ) := by
        funext n
        by_cases hn : (n : ℝ) = 0
        · simp [hn]
        · field_simp [hcne, hn]
      rw [← hfun]
      exact h
    exact Real.not_summable_one_div_natCast hharmonic
  · intro hk
    rw [hk]
    exact term_neg_one_summable

end

end awesome_exams.ma127.midterm.y2021_spring.p2_3
