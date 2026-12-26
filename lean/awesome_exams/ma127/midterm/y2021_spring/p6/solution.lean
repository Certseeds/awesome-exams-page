module

public import awesome_exams.ma127.midterm.y2021_spring.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p6

@[expose] public section

open Filter MeasureTheory
open scoped Topology Interval

private lemma sq_sum_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  rcases eq_or_ne p.1 0 with h1 | h1
  · have h2 : p.2 ≠ 0 := by
      intro h2
      apply hp
      ext <;> simp [h1, h2]
    nlinarith [sq_pos_of_ne_zero h2]
  · nlinarith [sq_pos_of_ne_zero h1]

private lemma p6_1_bound {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ‖p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)‖ ≤ |p.1| := by
  have hden : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (sq_sum_pos_of_ne_zero hp)
  have hle : |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg p.1]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- 第 6-1 题。 -/
theorem p6_1 : p6_1_stmt := by
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] ((0 : ℝ), (0 : ℝ)),
      ‖p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)‖ ≤ |p.1| := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact p6_1_bound hp
  have htend : Tendsto (fun p : ℝ × ℝ => |p.1|) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun p : ℝ × ℝ => |p.1|) := by fun_prop
    have h := (hcont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {((0 : ℝ), (0 : ℝ))}ᶜ))
    simpa using h
  exact squeeze_zero_norm' hbound htend

private lemma tendsto_path_x0 :
    Tendsto (fun y : ℝ => ((0 : ℝ), y)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun y : ℝ => ((0 : ℝ), y)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hy

private lemma tendsto_path_cubic :
    Tendsto (fun y : ℝ => (y ^ 3, y)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun y : ℝ => (y ^ 3, y)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hy

/-- 第 6-2 题。 -/
theorem p6_2 : p6_2_stmt := by
  rintro ⟨L, hL⟩
  let G : ℝ × ℝ → ℝ := fun p =>
    (p.1 * p.2 ^ 3 + 2 * p.1 ^ 2 * p.2 ^ 4) / (p.1 ^ 2 + p.2 ^ 6)
  change Tendsto G (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L) at hL
  -- 路径 x = 0，极限为 0
  have h1 : Tendsto (fun y : ℝ => G (0, y)) (𝓝[≠] (0 : ℝ)) (𝓝 L) := hL.comp tendsto_path_x0
  have hfun0 : (fun y : ℝ => G (0, y)) = fun _ : ℝ => (0 : ℝ) := by
    funext y
    simp [G]
  have h1' : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    rw [hfun0] at h1
    exact h1
  have hL0 : L = 0 := tendsto_nhds_unique h1' tendsto_const_nhds
  -- 路径 x = y^3，极限为 1/2
  have h2 : Tendsto (fun y : ℝ => G (y ^ 3, y)) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    hL.comp tendsto_path_cubic
  have heq : (fun y : ℝ => G (y ^ 3, y)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun y : ℝ => (1 + 2 * y ^ 4) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [G]
    have hy0 : y ≠ 0 := by simpa using hy
    field_simp [hy0]
    ring
  have h2' : Tendsto (fun y : ℝ => (1 + 2 * y ^ 4) / 2) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    h2.congr' heq
  have hlim : Tendsto (fun y : ℝ => (1 + 2 * y ^ 4) / 2) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
    have hcont : Continuous (fun y : ℝ => (1 + 2 * y ^ 4) / 2) := by fun_prop
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hLhalf : L = 1 / 2 := tendsto_nhds_unique h2' hlim
  rw [hL0] at hLhalf
  norm_num at hLhalf

end

end awesome_exams.ma127.midterm.y2021_spring.p6
