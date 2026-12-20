module

public import awesome_exams.ma117.final.y2019_fall.p1_1.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p1_1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  intro k hk
  have hev1 : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ 100 < Real.rpow x (0.0001 : ℝ) := by
    have hlo : (fun x : ℝ => (Real.log x) ^ (100 : ℝ)) =o[atTop]
        (fun x : ℝ => x ^ (0.0001 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop 100 (by norm_num)
    have hlo' : (fun x : ℝ => (Real.log x) ^ 100) =o[atTop]
        (fun x : ℝ => Real.rpow x (0.0001 : ℝ)) := by
      simpa [Real.rpow_natCast] using hlo
    have h := (Asymptotics.isLittleO_iff.mp hlo') (c := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx1
    have hpowpos : 0 < Real.rpow x (0.0001 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hn1 : ‖(Real.log x) ^ 100‖ = (Real.log x) ^ 100 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlogpos.le 100)]
    have hn2 : ‖Real.rpow x (0.0001 : ℝ)‖ = Real.rpow x (0.0001 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hpowpos.le]
    rw [hn1, hn2] at hx
    have hhalf : (1 / 2 : ℝ) * Real.rpow x (0.0001 : ℝ) <
        Real.rpow x (0.0001 : ℝ) := by
      nlinarith [hpowpos]
    calc (Real.log x) ^ 100 ≤ (1 / 2 : ℝ) * Real.rpow x (0.0001 : ℝ) := hx
      _ < Real.rpow x (0.0001 : ℝ) := hhalf
  have hev2 : ∀ᶠ x : ℝ in atTop,
      Real.rpow x (0.0001 : ℝ) < Real.rpow (2 : ℝ) (k * x) := by
    have hb : 0 < Real.log 2 * k := mul_pos (Real.log_pos (by norm_num)) hk
    have hlo : (fun x : ℝ => x ^ (0.0001 : ℝ)) =o[atTop]
        (fun x : ℝ => Real.exp ((Real.log 2 * k) * x)) :=
      isLittleO_rpow_exp_pos_mul_atTop 0.0001 hb
    have hlo' : (fun x : ℝ => Real.rpow x (0.0001 : ℝ)) =o[atTop]
        (fun x : ℝ => Real.rpow (2 : ℝ) (k * x)) := by
      have hfun : (fun x : ℝ => Real.rpow (2 : ℝ) (k * x)) =
          fun x : ℝ => Real.exp ((Real.log 2 * k) * x) := by
        funext x
        change (2 : ℝ) ^ (k * x) = Real.exp ((Real.log 2 * k) * x)
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (k * x)]
        congr 1
        ring
      rw [hfun]
      simpa using hlo
    have h := (Asymptotics.isLittleO_iff.mp hlo') (c := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hpowpos : 0 < Real.rpow x (0.0001 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hexp_pos : 0 < Real.rpow (2 : ℝ) (k * x) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hn1 : ‖Real.rpow x (0.0001 : ℝ)‖ = Real.rpow x (0.0001 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hpowpos.le]
    have hn2 : ‖Real.rpow (2 : ℝ) (k * x)‖ = Real.rpow (2 : ℝ) (k * x) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hexp_pos.le]
    rw [hn1, hn2] at hx
    have hhalf : (1 / 2 : ℝ) * Real.rpow (2 : ℝ) (k * x) <
        Real.rpow (2 : ℝ) (k * x) := by
      nlinarith [hexp_pos]
    calc Real.rpow x (0.0001 : ℝ)
        ≤ (1 / 2 : ℝ) * Real.rpow (2 : ℝ) (k * x) := hx
      _ < Real.rpow (2 : ℝ) (k * x) := hhalf
  have hev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ 100 < Real.rpow x (0.0001 : ℝ) ∧
        Real.rpow x (0.0001 : ℝ) < Real.rpow (2 : ℝ) (k * x) :=
    hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 0 + 1, by positivity, ?_⟩
  intro x hx
  have hNx : N ≤ x := by
    have h1 : N ≤ max N 0 := le_max_left N 0
    linarith
  exact hN x hNx

end

end awesome_exams.ma117.final.y2019_fall.p1_1
