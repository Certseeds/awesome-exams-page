module

public import awesome_exams.ma117.final.y2021_fall.p2_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p2_4

open Filter
open scoped Topology

public section

private lemma tendsto_log_one_add_div :
    Tendsto (fun v : ℝ => Real.log (1 + v) / v) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hlog : HasDerivAt Real.log (1 : ℝ) 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hs := hlog.tendsto_slope_zero
  convert hs using 1
  funext t
  rw [Real.log_one, sub_zero, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

private lemma limit_expr (a : ℝ) :
    Tendsto (expr2_4 a) atTop (𝓝 (Real.exp (2 * a))) := by
  by_cases ha : a = 0
  · subst a
    have hlim : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have hEq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[atTop] expr2_4 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := hx.ne'
      unfold expr2_4
      have hbase : (x + 0) / (x - 0) = 1 := by
        rw [add_zero, sub_zero, div_self hx0]
      rw [hbase]
      exact (Real.one_rpow x).symm
    have h0 : Tendsto (expr2_4 0) atTop (𝓝 (1 : ℝ)) := Tendsto.congr' hEq hlim
    simpa using h0
  · have ha2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    have hx_sub : Tendsto (fun x : ℝ => x - a) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-a) (tendsto_id (α := ℝ))
      simpa [sub_eq_add_neg] using h
    have ha_div : Tendsto (fun x : ℝ => a / (x - a)) atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := a)).div_atTop hx_sub
      simpa using h
    have hu0 : Tendsto (fun x : ℝ => 2 * a / (x - a)) atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := 2 * a)).div_atTop hx_sub
      simpa using h
    have hev_pos : ∀ᶠ x : ℝ in atTop, |a| + 1 < x := eventually_gt_atTop (|a| + 1)
    have hu_punct : Tendsto (fun x : ℝ => 2 * a / (x - a)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu0, ?_⟩
      filter_upwards [hev_pos] with x hx
      have hxa : x - a ≠ 0 := by
        have h1 : a ≤ |a| := le_abs_self a
        linarith
      exact div_ne_zero ha2 hxa
    have hratio : Tendsto (fun x : ℝ => Real.log (1 + 2 * a / (x - a)) / (2 * a / (x - a)))
        atTop (𝓝 (1 : ℝ)) :=
      tendsto_log_one_add_div.comp hu_punct
    have hx_ratio : Tendsto (fun x : ℝ => x / (x - a)) atTop (𝓝 (1 : ℝ)) := by
      have hbase : Tendsto (fun x : ℝ => 1 + a / (x - a)) atTop (𝓝 (1 : ℝ)) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add ha_div
        simpa using h
      have hEq : (fun x : ℝ => 1 + a / (x - a)) =ᶠ[atTop] (fun x : ℝ => x / (x - a)) := by
        filter_upwards [hev_pos] with x hx
        have hxa : x - a ≠ 0 := by
          have h1 : a ≤ |a| := le_abs_self a
          linarith
        field_simp [hxa]
        ring
      exact Tendsto.congr' hEq hbase
    have hux : Tendsto (fun x : ℝ => (2 * a / (x - a)) * x) atTop (𝓝 (2 * a)) := by
      have hconst : Tendsto (fun x : ℝ => (2 * a) * (x / (x - a))) atTop (𝓝 ((2 * a) * 1)) :=
        tendsto_const_nhds.mul hx_ratio
      have hEq : (fun x : ℝ => (2 * a) * (x / (x - a))) =ᶠ[atTop]
          (fun x : ℝ => (2 * a / (x - a)) * x) := by
        filter_upwards [hev_pos] with x hx
        have hxa : x - a ≠ 0 := by
          have h1 : a ≤ |a| := le_abs_self a
          linarith
        field_simp [hxa]
      exact Tendsto.congr' hEq (by simpa using hconst)
    have hlog_mul : Tendsto (fun x : ℝ => x * Real.log (1 + 2 * a / (x - a)))
        atTop (𝓝 (2 * a)) := by
      have hprod : Tendsto
          (fun x : ℝ => (Real.log (1 + 2 * a / (x - a)) / (2 * a / (x - a))) *
            ((2 * a / (x - a)) * x)) atTop (𝓝 (1 * (2 * a))) :=
        hratio.mul hux
      have hEq : (fun x : ℝ => (Real.log (1 + 2 * a / (x - a)) / (2 * a / (x - a))) *
            ((2 * a / (x - a)) * x)) =ᶠ[atTop]
          (fun x : ℝ => x * Real.log (1 + 2 * a / (x - a))) := by
        filter_upwards [hev_pos] with x hx
        have hxa : x - a ≠ 0 := by
          have h1 : a ≤ |a| := le_abs_self a
          linarith
        have hu_ne : 2 * a / (x - a) ≠ 0 := div_ne_zero ha2 hxa
        field_simp [hu_ne]
      exact Tendsto.congr' hEq (by simpa using hprod)
    have harg : Tendsto (fun x : ℝ => Real.log ((x + a) / (x - a)) * x)
        atTop (𝓝 (2 * a)) := by
      have hEq : (fun x : ℝ => x * Real.log (1 + 2 * a / (x - a))) =ᶠ[atTop]
          (fun x : ℝ => Real.log ((x + a) / (x - a)) * x) := by
        filter_upwards [hev_pos] with x hx
        have hxa : x - a ≠ 0 := by
          have h1 : a ≤ |a| := le_abs_self a
          linarith
        have hbase_eq : (x + a) / (x - a) = 1 + 2 * a / (x - a) := by
          field_simp [hxa]
          ring
        rw [hbase_eq]
        ring
      exact Tendsto.congr' hEq hlog_mul
    have hexp : Tendsto (fun x : ℝ => Real.exp (Real.log ((x + a) / (x - a)) * x))
        atTop (𝓝 (Real.exp (2 * a))) :=
      (Real.continuous_exp.tendsto (2 * a)).comp harg
    have hEqExpr : (fun x : ℝ => Real.exp (Real.log ((x + a) / (x - a)) * x)) =ᶠ[atTop]
        expr2_4 a := by
      filter_upwards [hev_pos] with x hx
      have hbase_pos : 0 < (x + a) / (x - a) := by
        have h1 : a ≤ |a| := le_abs_self a
        have h2 : -|a| ≤ a := neg_abs_le a
        have hxsub : 0 < x - a := by linarith
        have hxadd : 0 < x + a := by linarith
        exact div_pos hxadd hxsub
      unfold expr2_4
      exact (Real.rpow_def_of_pos hbase_pos x).symm
    exact Tendsto.congr' hEqExpr hexp

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  intro a
  constructor
  · intro h
    have hlim := limit_expr a
    have hexp8 : Real.exp (2 * a) = (8 : ℝ) := tendsto_nhds_unique hlim h
    have h2a : 2 * a = Real.log 8 := by
      have h8pos : 0 < (8 : ℝ) := by norm_num
      exact Real.exp_injective (by rw [hexp8, Real.exp_log h8pos])
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith [h2a, hlog8]
  · intro haeq
    have hlim := limit_expr a
    have h2a : 2 * a = 3 * Real.log 2 := by rw [haeq]; ring
    have hexp8 : Real.exp (2 * a) = (8 : ℝ) := by
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      rw [h2a, hlog8.symm, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    simpa [hexp8] using hlim

end

end awesome_exams.ma117.final.y2021_fall.p2_4
