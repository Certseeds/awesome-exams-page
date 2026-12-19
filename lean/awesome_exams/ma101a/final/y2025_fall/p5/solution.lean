module

public import awesome_exams.ma101a.final.y2025_fall.p5.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p5

open Filter MeasureTheory
open scoped Topology

public section

/-- 在 $[0,1]$ 上 $\ln(1+t)$ 连续。 -/
private lemma continuousOn_log_one_add_Icc :
    ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun t : ℝ => 1 + t) (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  refine h1.log ?_
  intro x hx
  have : 0 ≤ x := hx.1
  linarith

/-- 对 $x>-1$，$L(x)=\ln(1+x)-x+x^2/2$ 的导数为 $x^2/(1+x)$。 -/
private lemma hasDerivAt_log_expr {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2) (x ^ 2 / (1 + x)) x := by
  have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
    (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + x)⁻¹ x := by
    have h := (Real.hasDerivAt_log hx.ne').comp x hlin
    simpa [Function.comp_def] using h
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    convert h using 1
    norm_num
  have h := (hlog.sub (hasDerivAt_id x)).add hsq
  have hfun :
      (fun t : ℝ => Real.log (1 + t)) - (id : ℝ → ℝ) +
          (fun t : ℝ => t ^ 2 / 2) =
        fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2 := by
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, id_eq]
  rw [hfun] at h
  convert h using 1
  field_simp [hx.ne']
  ring

/-- 对 $0\le y\le1$，$0\le\ln(1+y)-y+y^2/2$。 -/
private lemma log_one_add_lower (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Real.log (1 + y) - y + y ^ 2 / 2 := by
  let L : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have hcont : ContinuousOn L (Set.Icc 0 1) := by
    have hlog := continuousOn_log_one_add_Icc
    have hpoly : ContinuousOn (fun t : ℝ => t ^ 2 / 2) (Set.Icc 0 1) :=
      ((by fun_prop : Continuous (fun t : ℝ => t ^ 2)).div_const 2).continuousOn
    have h := (hlog.sub continuousOn_id).add hpoly
    have hfun : ((fun t : ℝ => Real.log (1 + t)) - (id : ℝ → ℝ) +
        (fun t : ℝ => t ^ 2 / 2)) = L := by
      ext t
      simp only [Pi.sub_apply, Pi.add_apply, id_eq, L]
    rw [hfun] at h
    exact h
  have hdiff : DifferentiableOn ℝ L (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_log_expr (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn L (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff
    intro x hx
    rw [interior_Icc] at hx
    rw [show deriv L x = x ^ 2 / (1 + x) from
      (hasDerivAt_log_expr (by linarith [hx.1])).deriv]
    have h1x : 0 < 1 + x := by linarith [hx.1]
    exact div_nonneg (sq_nonneg x) h1x.le
  have h0 : L 0 = 0 := by norm_num [L]
  have hmono_y : L 0 ≤ L y := hmono (by constructor <;> norm_num) ⟨hy0, hy1⟩ hy0
  have hLy : 0 ≤ L y := by simpa [h0] using hmono_y
  exact hLy

/-- 对 $0\le y\le1$，$\ln(1+y)-y+y^2/2\le y^3/3$。 -/
private lemma log_one_add_upper (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.log (1 + y) - y + y ^ 2 / 2 ≤ y ^ 3 / 3 := by
  let M : ℝ → ℝ := fun t =>
    t ^ 3 / 3 - (Real.log (1 + t) - t + t ^ 2 / 2)
  have hMderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt M (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hL := hasDerivAt_log_expr h1x
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 3
      convert h using 1
      norm_num
    have h := h3.sub hL
    have hfun :
        (fun t : ℝ => t ^ 3 / 3) -
            (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2) = M := by
      ext t
      simp only [M, Pi.sub_apply]
    rw [hfun] at h
    convert h using 1
    field_simp [h1x.ne']
    ring
  have hcont : ContinuousOn M (Set.Icc 0 1) := by
    have hlog := continuousOn_log_one_add_Icc
    have hpoly2 : ContinuousOn (fun t : ℝ => t ^ 2 / 2) (Set.Icc 0 1) :=
      ((by fun_prop : Continuous (fun t : ℝ => t ^ 2)).div_const 2).continuousOn
    have hpoly3 : ContinuousOn (fun t : ℝ => t ^ 3 / 3) (Set.Icc 0 1) :=
      ((by fun_prop : Continuous (fun t : ℝ => t ^ 3)).div_const 3).continuousOn
    have hLcont : ContinuousOn
        (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2) (Set.Icc 0 1) :=
      (hlog.sub continuousOn_id).add hpoly2
    have h := hpoly3.sub hLcont
    have hfun :
        (fun t : ℝ => t ^ 3 / 3) -
            (fun t : ℝ => Real.log (1 + t) - t + t ^ 2 / 2) = M := by
      ext t
      simp only [M, Pi.sub_apply]
    rw [hfun] at h
    exact h
  have hdiff : DifferentiableOn ℝ M (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx
    exact (hMderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn M (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff
    intro x hx
    rw [interior_Icc] at hx
    rw [show deriv M x = x ^ 3 / (1 + x) from (hMderiv x hx).deriv]
    have h1x : 0 < 1 + x := by linarith [hx.1]
    exact div_nonneg (pow_nonneg hx.1.le 3) h1x.le
  have h0 : M 0 = 0 := by norm_num [M]
  have hmono_y : M 0 ≤ M y := hmono (by constructor <;> norm_num) ⟨hy0, hy1⟩ hy0
  have hMy : 0 ≤ M y := by simpa [h0] using hmono_y
  simp only [M, sub_nonneg] at hMy
  exact hMy

/-- 第 5 题：利用 $\ln(1+y)=y-y^2/2+O(y^3)$ 的一致三阶估计，
把积分被积函数一致控制在 $O(1/n^2)$。 -/
theorem p5 : p5_stmt := by
  let E : ℕ → ℝ → ℝ := fun n x =>
    Real.exp (-x) * (1 + x / (n : ℝ)) ^ n -
      Real.exp (-x ^ 2 / (2 * (n : ℝ)))
  change Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, |E n x|) atTop (𝓝 0)
  -- 一致估计：n≥1、x∈[0,1] 时 |E n x| ≤ 2/(3 n²)
  have hpt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |E n x| ≤ 2 / (3 * (n : ℝ) ^ 2) := by
    intro n hn x hx
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    let y : ℝ := x / (n : ℝ)
    have hy0 : 0 ≤ y := div_nonneg hx0 hnpos.le
    have hy1 : y ≤ 1 := by
      rw [show y = x / (n : ℝ) from rfl]
      rw [div_le_one hnpos]
      linarith
    have hbase_pos : 0 < 1 + y := by linarith
    have hL0 : 0 ≤ Real.log (1 + y) - y + y ^ 2 / 2 :=
      log_one_add_lower y hy0 hy1
    have hL1 : Real.log (1 + y) - y + y ^ 2 / 2 ≤ y ^ 3 / 3 :=
      log_one_add_upper y hy0 hy1
    let δ : ℝ := (n : ℝ) * (Real.log (1 + y) - y + y ^ 2 / 2)
    let A : ℝ := x ^ 2 / (2 * (n : ℝ))
    have hδ0 : 0 ≤ δ := mul_nonneg hnpos.le hL0
    have hδ_le : δ ≤ 1 / (3 * (n : ℝ) ^ 2) := by
      have hδ1 : δ ≤ (n : ℝ) * (y ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hL1 hnpos.le
      have hδ_eq : (n : ℝ) * (y ^ 3 / 3) = x ^ 3 / (3 * (n : ℝ) ^ 2) := by
        simp only [y]
        field_simp [hnpos.ne']
      have hx3le : x ^ 3 ≤ 1 := by
        have h := pow_le_pow_left₀ hx0 hx1 3
        simpa using h
      have hdenpos : 0 < 3 * (n : ℝ) ^ 2 := by positivity
      calc
        δ ≤ (n : ℝ) * (y ^ 3 / 3) := hδ1
        _ = x ^ 3 / (3 * (n : ℝ) ^ 2) := hδ_eq
        _ ≤ 1 / (3 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hx3le hdenpos.le
    have hδ_one : δ ≤ 1 := by
      have hdenpos : 0 < 3 * (n : ℝ) ^ 2 := by positivity
      have hden_ge : 1 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
      have hfrac : 1 / (3 * (n : ℝ) ^ 2) ≤ 1 :=
        (div_le_iff₀ hdenpos).mpr (by simpa using hden_ge)
      linarith
    have hA0 : 0 ≤ A := by
      simp only [A]
      exact div_nonneg (sq_nonneg x) (by positivity)
    -- 幂与指数恒等式
    have hpow : Real.exp ((n : ℝ) * Real.log (1 + y)) = (1 + y) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
    have harg : -x + (n : ℝ) * Real.log (1 + y) = δ - A := by
      simp only [δ, A, y]
      field_simp [hnpos.ne']
      ring
    have hG_eq : E n x = Real.exp (δ - A) - Real.exp (-A) := by
      simp only [E]
      have hbase_eq : 1 + x / (n : ℝ) = 1 + y := by simp only [y]
      rw [hbase_eq, ← hpow, ← Real.exp_add]
      have hAneg : -x ^ 2 / (2 * (n : ℝ)) = -A := by
        simp only [A]
        ring
      rw [hAneg, harg]
    have hfactor : Real.exp (δ - A) - Real.exp (-A) =
        Real.exp (-A) * (Real.exp δ - 1) := by
      rw [show δ - A = (-A) + δ by ring, Real.exp_add]
      ring
    have hexpA_pos : 0 < Real.exp (-A) := Real.exp_pos _
    have hexpA_le_one : Real.exp (-A) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hδ_abs_one : |δ| ≤ 1 := by
      rw [abs_of_nonneg hδ0]
      exact hδ_one
    have h_expδ : |Real.exp δ - 1| ≤ 2 * δ := by
      have h := Real.abs_exp_sub_one_le hδ_abs_one
      rwa [abs_of_nonneg hδ0] at h
    rw [hG_eq, hfactor, abs_mul, abs_of_pos hexpA_pos]
    calc
      Real.exp (-A) * |Real.exp δ - 1|
          ≤ 1 * |Real.exp δ - 1| :=
            mul_le_mul_of_nonneg_right hexpA_le_one (abs_nonneg _)
      _ ≤ 2 * δ := by simpa using h_expδ
      _ ≤ 2 * (1 / (3 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hδ_le (by norm_num)
      _ = 2 / (3 * (n : ℝ) ^ 2) := by ring
  -- 积分范数的一致界
  have hbound_int : ∀ n : ℕ, 1 ≤ n →
      ‖∫ x in (0 : ℝ)..1, |E n x|‖ ≤ 2 / (3 * (n : ℝ) ^ 2) := by
    intro n hn
    have hle : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖|E n x|‖ ≤ 2 / (3 * (n : ℝ) ^ 2) := by
      intro x hx
      have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hxIoc
      have h := hpt n hn x hxIcc
      simpa [Real.norm_eq_abs, abs_abs] using h
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 2 / (3 * (n : ℝ) ^ 2))
      (f := fun x : ℝ => |E n x|) hle
    simpa using h
  have hbound_eventual :
      ∀ᶠ n : ℕ in atTop, ‖∫ x in (0 : ℝ)..1, |E n x|‖ ≤ 2 / (3 * (n : ℝ) ^ 2) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn => hbound_int n hn⟩
  -- 界函数趋于 0
  have hlim : Tendsto (fun n : ℕ => 2 / (3 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv2 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using hinv.pow 2
    have h := hinv2.const_mul (2 / 3 : ℝ)
    have hfun : (fun n : ℕ => (2 / 3 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ 2) =
        fun n : ℕ => 2 / (3 * (n : ℝ) ^ 2) := by
      funext n
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp [hn']
    rw [hfun] at h
    simpa using h
  have hnorm_lim :
      Tendsto (fun n : ℕ => ‖∫ x in (0 : ℝ)..1, |E n x|‖) atTop (𝓝 0) :=
    squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun _ _ => norm_nonneg _⟩)
      hbound_eventual hlim
  have hint_lim :
      Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, |E n x|) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using hnorm_lim
  exact hint_lim

end

end awesome_exams.ma101a.final.y2025_fall.p5
