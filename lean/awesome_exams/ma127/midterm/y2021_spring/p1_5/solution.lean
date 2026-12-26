module

public import awesome_exams.ma127.midterm.y2021_spring.p1_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_5

@[expose] public section

open Filter MeasureTheory
open scoped Topology Interval

private lemma tendsto_inv_sq_nhdsWithin :
    Tendsto (fun y : ℝ => 1 / y ^ 2) (𝓝[≠] (0 : ℝ)) atTop := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
      have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sq_pos_of_ne_zero (by simpa using hy)
  have hinv := tendsto_inv_nhdsGT_zero.comp hsq
  simpa [one_div, Function.comp_def] using hinv

private lemma exp_arg_diag {y : ℝ} (hy : y ≠ 0) :
    Real.log (1 + y * y) * (1 / (y ^ 2 + y ^ 2)) =
      (1 / 2) * ((1 / y ^ 2) * Real.log (1 + 1 / (1 / y ^ 2))) := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have h1 : (1 : ℝ) / (1 / y ^ 2) = y ^ 2 := by
    rw [one_div_div]
    simp
  rw [h1]
  have h2 : y * y = y ^ 2 := by ring
  rw [h2]
  field_simp [hy2]
  ring

private lemma exp_arg_neg {y : ℝ} (hy : y ≠ 0) :
    Real.log (1 + y * (-y)) * (1 / (y ^ 2 + (-y) ^ 2)) =
      (1 / 2) * ((1 / y ^ 2) * Real.log (1 + (-1 : ℝ) / (1 / y ^ 2))) := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have h1pos : (1 : ℝ) / (1 / y ^ 2) = y ^ 2 := by
    rw [one_div_div]
    simp
  have h1 : (-1 : ℝ) / (1 / y ^ 2) = -(y ^ 2) := by
    have hneg : (-1 : ℝ) / (1 / y ^ 2) = - ((1 : ℝ) / (1 / y ^ 2)) := by ring
    rw [hneg, h1pos]
  rw [h1]
  have h2 : y * (-y) = -(y ^ 2) := by ring
  have h3 : y ^ 2 + (-y) ^ 2 = y ^ 2 + y ^ 2 := by ring
  rw [h2, h3]
  field_simp [hy2]
  ring

private lemma tendsto_path_diag :
    Tendsto (fun y : ℝ => (y, y)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun y : ℝ => (y, y)) := by fun_prop
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    simp [hy0]

private lemma tendsto_path_neg :
    Tendsto (fun y : ℝ => (y, -y)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun y : ℝ => (y, -y)) := by fun_prop
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    simp [hy0]

theorem p1_5 : p1_5_stmt := by
  rintro ⟨L, hL⟩
  let F : ℝ × ℝ → ℝ := fun p =>
    (1 + p.1 * p.2) ^ ((1 : ℝ) / (p.1 ^ 2 + p.2 ^ 2))
  change Tendsto F (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L) at hL
  -- 路径 y = x
  have hpath1 : Tendsto (fun y : ℝ => F (y, y)) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    hL.comp tendsto_path_diag
  have hX := tendsto_inv_sq_nhdsWithin
  have hinner : Tendsto (fun y : ℝ => (1 / y ^ 2) * Real.log (1 + 1 / (1 / y ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (1 : ℝ)).comp hX
  have hhalf : Tendsto (fun y : ℝ => (1 / 2) * ((1 / y ^ 2) * Real.log (1 + 1 / (1 / y ^ 2))))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
    have h := hinner.const_mul ((1 : ℝ) / 2)
    simpa using h
  have hexp1 : Tendsto (fun y : ℝ => Real.exp
      ((1 / 2) * ((1 / y ^ 2) * Real.log (1 + 1 / (1 / y ^ 2)))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp ((1 : ℝ) / 2))) := hhalf.rexp
  have hF_eq1 : (fun y : ℝ => F (y, y)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun y : ℝ => Real.exp ((1 / 2) * ((1 / y ^ 2) * Real.log (1 + 1 / (1 / y ^ 2)))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    have hbase : 0 < 1 + y * y := by nlinarith [sq_nonneg y]
    simp only [F]
    rw [Real.rpow_def_of_pos hbase]
    congr 1
    exact exp_arg_diag hy0
  have hlim1 : Tendsto (fun y : ℝ => F (y, y)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp ((1 : ℝ) / 2))) := hexp1.congr' hF_eq1.symm
  have hL1 : L = Real.exp ((1 : ℝ) / 2) := tendsto_nhds_unique hpath1 hlim1
  -- 路径 y = -x
  have hpath2 : Tendsto (fun y : ℝ => F (y, -y)) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    hL.comp tendsto_path_neg
  have hinner2 : Tendsto (fun y : ℝ => (1 / y ^ 2) * Real.log (1 + (-1 : ℝ) / (1 / y ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 : ℝ)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-1 : ℝ)).comp hX
  have hhalf2 :
      Tendsto (fun y : ℝ => (1 / 2) * ((1 / y ^ 2) * Real.log (1 + (-1 : ℝ) / (1 / y ^ 2))))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 : ℝ) / 2)) := by
    have h := hinner2.const_mul ((1 : ℝ) / 2)
    have hval : (1 : ℝ) / 2 * (-1 : ℝ) = -(1 : ℝ) / 2 := by ring
    rw [hval] at h
    exact h
  have hexp2 : Tendsto (fun y : ℝ => Real.exp
      ((1 / 2) * ((1 / y ^ 2) * Real.log (1 + (-1 : ℝ) / (1 / y ^ 2)))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp (-(1 : ℝ) / 2))) := hhalf2.rexp
  have hF_eq2 : (fun y : ℝ => F (y, -y)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun y : ℝ => Real.exp ((1 / 2) * ((1 / y ^ 2) * Real.log (1 + (-1 : ℝ) / (1 / y ^ 2)))) := by
    have hIoo : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), y ∈ Set.Ioo (-1 : ℝ) 1 :=
      nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)
        (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hIoo, self_mem_nhdsWithin] with y hy hyn
    have hy0 : y ≠ 0 := by simpa using hyn
    have hbase : 0 < 1 + y * (-y) := by
      have h1 : 0 < 1 - y := by linarith [hy.2]
      have h2 : 0 < 1 + y := by linarith [hy.1]
      have hprod : 0 < (1 - y) * (1 + y) := mul_pos h1 h2
      nlinarith [hprod]
    simp only [F]
    rw [Real.rpow_def_of_pos hbase]
    congr 1
    exact exp_arg_neg hy0
  have hlim2 : Tendsto (fun y : ℝ => F (y, -y)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp (-(1 : ℝ) / 2))) := hexp2.congr' hF_eq2.symm
  have hL2 : L = Real.exp (-(1 : ℝ) / 2) := tendsto_nhds_unique hpath2 hlim2
  have heq : Real.exp ((1 : ℝ) / 2) = Real.exp (-(1 : ℝ) / 2) := by
    rw [← hL1, ← hL2]
  have hhalf_eq : (1 : ℝ) / 2 = -(1 : ℝ) / 2 := Real.exp_injective heq
  norm_num at hhalf_eq

end

end awesome_exams.ma127.midterm.y2021_spring.p1_5
