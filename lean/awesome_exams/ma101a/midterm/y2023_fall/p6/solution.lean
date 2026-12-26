module

public import awesome_exams.ma101a.midterm.y2023_fall.p6.statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p6

open Filter
open scoped Topology

public section

private lemma f_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : f x = 0 := by
  unfold f
  rw [ite_eq_right (not_lt.mpr hx)]

private lemma abs_f_le_exp {x : ℝ} (hx : |x| < 1) :
    |f x| ≤ Real.exp (-(1 / (1 - x ^ 2))) := by
  unfold f
  rw [ite_eq_left hx, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (Real.abs_sin_le_one _)

private lemma continuousAt_of_abs_eq_one {x : ℝ} (hx : |x| = 1) : ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hfx : f x = 0 := f_eq_zero_of_one_le_abs (le_of_eq hx.symm)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (-Real.log ε) 0)
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hexp_lt : Real.exp (-(M : ℝ)) < ε := by
    have : -(M : ℝ) < Real.log ε := by linarith [lt_of_le_of_lt (le_max_left _ _) hM]
    exact (Real.lt_log_iff_exp_lt hε).mp this
  refine ⟨min (1 / (3 * (M : ℝ))) 1, lt_min (by positivity) one_pos, ?_⟩
  intro y hy
  rw [Real.dist_eq, hfx, sub_zero]
  by_cases hylt : |y| < 1
  · have hdiff : |y - x| < min (1 / (3 * (M : ℝ))) 1 := by simpa [Real.dist_eq] using hy
    have hdiff1 : |y - x| < 1 / (3 * (M : ℝ)) := lt_of_lt_of_le hdiff (min_le_left _ _)
    have hdiff2 : |y - x| < 1 := lt_of_lt_of_le hdiff (min_le_right _ _)
    have hsum : |y + x| < 3 := by
      calc |y + x| = |(y - x) + 2 * x| := by ring_nf
        _ ≤ |y - x| + |2 * x| := abs_add_le _ _
        _ = |y - x| + 2 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |y - x| + 2 := by rw [hx]; ring
        _ < 1 + 2 := by linarith
        _ = 3 := by norm_num
    have h1my2_pos : 0 < 1 - y ^ 2 := by
      have : y ^ 2 < 1 := by nlinarith [sq_abs y, abs_nonneg y]
      linarith
    have hx_sq : x ^ 2 = 1 := by
      have := sq_abs x
      rw [hx] at this
      linarith
    have h1my2_lt : 1 - y ^ 2 < 1 / (M : ℝ) := by
      have hfac' : 1 - y ^ 2 = |y - x| * |y + x| := by
        rw [show 1 - y ^ 2 = |1 - y ^ 2| from (abs_of_pos h1my2_pos).symm,
          ← hx_sq, show x ^ 2 - y ^ 2 = -(y - x) * (y + x) by ring, abs_mul, abs_neg]
      rw [hfac']
      have hmul : |y - x| * |y + x| < (1 / (3 * (M : ℝ))) * 3 := by
        exact mul_lt_mul'' hdiff1 hsum (abs_nonneg _) (abs_nonneg _)
      have : (1 / (3 * (M : ℝ))) * 3 = 1 / (M : ℝ) := by field_simp
      linarith
    have hinv_gt : (M : ℝ) < 1 / (1 - y ^ 2) := by
      exact (lt_one_div hMpos h1my2_pos).mpr h1my2_lt
    calc |f y| ≤ Real.exp (-(1 / (1 - y ^ 2))) := abs_f_le_exp hylt
      _ < Real.exp (-(M : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
      _ < ε := hexp_lt
  · rw [f_eq_zero_of_one_le_abs (not_lt.mp hylt), abs_zero]
    exact hε

private lemma continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hlt : |x| < 1
  · have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    have hcont : ContinuousAt (fun y : ℝ =>
        Real.exp (-(1 / (1 - y ^ 2))) * Real.sin (1 / (1 - y ^ 2))) x := by
      have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [sq_abs x, abs_nonneg x]
      have hfrac : ContinuousAt (fun y : ℝ => 1 / (1 - y ^ 2)) x :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden
      have hexp : ContinuousAt (fun y : ℝ => Real.exp (-(1 / (1 - y ^ 2)))) x :=
        (Real.continuous_exp.continuousAt).comp hfrac.neg
      have hsin : ContinuousAt (fun y : ℝ => Real.sin (1 / (1 - y ^ 2))) x :=
        Real.continuous_sin.continuousAt.comp hfrac
      exact hexp.mul hsin
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hlt] with y hy
    unfold f
    rw [ite_eq_left hy]
  · by_cases heq : |x| = 1
    · exact continuousAt_of_abs_eq_one heq
    · have hgt : 1 < |x| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact (f_eq_zero_of_one_le_abs (le_of_lt hy)).symm

private lemma not_mem_Icc_cases {z : ℝ} (hz : z ∉ Set.Icc (-2 : ℝ) 2) :
    2 < z ∨ z < -2 := by
  by_contra h
  push Not at h
  exact hz ⟨h.2, h.1⟩

/-- 第 6 题：$f$ 在 $\mathbb R$ 上一致连续。

先证 $f$ 在 $\mathbb R$ 上连续（$(-1,1)$ 与 $\{|x|>1\}$ 上显然连续，
$x=\pm1$ 处由 $|f(y)|\le e^{-1/(1-y^2)}\to0$ 得连续）。
再由 $f$ 在 $[-2,2]$ 上一致连续（Heine–Cantor 定理），取 $\delta\in(0,1)$；
当 $|x-y|<\delta$ 时，若不都在 $[-2,2]$ 内，则必有 $|x|\ge1$ 且 $|y|\ge1$，
故 $f(x)=f(y)=0$。 -/
theorem p6 : p6_stmt := by
  unfold p6_stmt
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_f.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hball⟩ := huc ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  intro x _ y _ hxy
  have hxy_d : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_1 : |x - y| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_right _ _)
  by_cases hxI : x ∈ Set.Icc (-2 : ℝ) 2
  · by_cases hyI : y ∈ Set.Icc (-2 : ℝ) 2
    · exact hball x hxI y hyI hxy_d
    · have hfx : f x = 0 := by
        apply f_eq_zero_of_one_le_abs
        rw [abs_lt] at hxy_1
        rcases not_mem_Icc_cases hyI with hy2 | hy2
        · have : 1 < x := by linarith
          exact le_of_lt (lt_of_lt_of_le this (le_abs_self x))
        · have : x < -1 := by linarith
          rw [abs_of_neg (by linarith : x < 0)]
          linarith
      have hfy : f y = 0 := by
        apply f_eq_zero_of_one_le_abs
        rcases not_mem_Icc_cases hyI with hy2 | hy2
        · rw [abs_of_pos (by linarith : 0 < y)]; linarith
        · rw [abs_of_neg (by linarith : y < 0)]; linarith
      rw [hfx, hfy, dist_self]
      exact hε
  · have hfx : f x = 0 := by
      apply f_eq_zero_of_one_le_abs
      rcases not_mem_Icc_cases hxI with hx2 | hx2
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
    have hfy : f y = 0 := by
      apply f_eq_zero_of_one_le_abs
      rw [abs_lt] at hxy_1
      rcases not_mem_Icc_cases hxI with hx2 | hx2
      · have : 1 < y := by linarith
        exact le_of_lt (lt_of_lt_of_le this (le_abs_self y))
      · have : y < -1 := by linarith
        rw [abs_of_neg (by linarith : y < 0)]
        linarith
    rw [hfx, hfy, dist_self]
    exact hε

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
