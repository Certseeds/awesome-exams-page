module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_7.statement

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_7

public section

/-!
# 第 1-7 题（判断题，答案“错”）的证明

原全称断言为假。取反例区间 $I = \mathbb{R}$ 与函数 $f(x) = x$、
$g(x) = 3 + \sin x$。

- $f(x) = x$ 在 $\mathbb{R}$ 上一致连续（恒等映射的一致连续性）；
- $g(x) = 3 + \sin x$ 在 $\mathbb{R}$ 上一致连续（$\sin$ 是 $1$-Lipschitz 的，
  加上常数仍一致连续）；
- 对一切 $x \in \mathbb{R}$ 有 $3 + \sin x \ge 2 > 1$，故 $|g(x)| > 1$；
- 但 $h(x) = \frac{x}{3 + \sin x}$ 在 $\mathbb{R}$ 上不一致连续。取
  $x_n = 2\pi n$、$y_n = 2\pi n + \frac{1}{n}$（$n \ge 3$），则
  $|x_n - y_n| = \frac{1}{n} \to 0$，而
  $$
  h(y_n) - h(x_n)
  = \frac{\frac{3}{n} - 2\pi n \sin\frac{1}{n}}{3\left(3 + \sin\frac{1}{n}\right)}.
  $$
  由 $\sin t \ge t - \frac{t^3}{6}$（$t \ge 0$）得 $n\sin\frac1n \ge
  1 - \frac{1}{6n^2} \ge \frac56$，于是分子小于等于
  $\frac{3}{n} - \frac{5\pi}{3} \le 1 - 5 = -4 \le -\frac52$，而分母满足
  $0 < 3\left(3 + \sin\frac1n\right) \le 10$，从而
  $h(y_n) - h(x_n) \le -\frac14$，即 $|h(y_n) - h(x_n)| \ge \frac14$。
  这说明对 $\varepsilon = \frac14$ 不存在所需的 $\delta > 0$，与一致连续性矛盾。
-/

/-- 反例函数 $h(x) = \frac{x}{3 + \sin x}$ 在 $\mathbb{R}$ 上不一致连续。 -/
private lemma not_uniformContinuousOn_div :
    ¬ UniformContinuousOn (fun x : ℝ => x / (3 + Real.sin x)) Set.univ := by
  intro hunif
  -- 把一致连续性展开为 $\varepsilon$-$\delta$ 形式，取 $\varepsilon = 1/4$。
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (1 / 4) (by norm_num)
  -- 取充分大的 $n$，使 $\frac{1}{n} < \delta$ 且 $n \ge 3$。
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hδpos
  let n : ℕ := k + 3
  have hn3 : 3 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1n_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast [n]
        linarith
    linarith
  -- 记 $s = \sin(1/n)$、$x = 2\pi n$、$y = 2\pi n + 1/n$。
  let s : ℝ := Real.sin (1 / (n : ℝ))
  let x : ℝ := 2 * Real.pi * (n : ℝ)
  let y : ℝ := 2 * Real.pi * (n : ℝ) + 1 / (n : ℝ)
  have hsy : Real.sin y = s := by
    have hy_eq : y = 1 / (n : ℝ) + (n : ℝ) * (2 * Real.pi) := by
      simp only [y]
      ring
    rw [hy_eq, Real.sin_add_nat_mul_two_pi]
  have hsx : Real.sin x = 0 := by
    have hx_eq : x = 0 + (n : ℝ) * (2 * Real.pi) := by
      simp only [x]
      ring
    rw [hx_eq, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  -- $|x - y| = 1/n < \delta$。
  have hdist_xy : dist x y < δ := by
    rw [Real.dist_eq]
    have hsub : x - y = -(1 / (n : ℝ)) := by
      simp only [x, y]
      ring
    rw [hsub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    exact h1n_lt
  have h3s_ne : (3 : ℝ) + s ≠ 0 := by
    have h := Real.neg_one_le_sin (1 / (n : ℝ))
    have : s = Real.sin (1 / (n : ℝ)) := rfl
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  -- $h(y) - h(x)$ 的显式表达。
  have hdiff :
      (fun x : ℝ => x / (3 + Real.sin x)) y - (fun x : ℝ => x / (3 + Real.sin x)) x
        = (3 / (n : ℝ) - 2 * Real.pi * (n : ℝ) * s) / (3 * (3 + s)) := by
    simp only [hsy, hsx, add_zero]
    simp only [x, y]
    field_simp [hn_ne, h3s_ne]
    ring
  -- 分子下界：$n s \ge 5/6$，从而 $3/n - 2\pi n s \le -5/2$。
  have hns : (5 : ℝ) / 6 ≤ (n : ℝ) * s := by
    have hsin := Real.sin_ge_sub_cube (x := 1 / (n : ℝ)) (by positivity)
    have h1 : (1 : ℝ) / (n : ℝ) - (1 / (n : ℝ)) ^ 3 / 6 ≤ s := hsin
    have heq : (n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 3 / 6)
        = 1 - 1 / (6 * (n : ℝ) ^ 2) := by
      field_simp [hn_ne]
    have hlow : (5 : ℝ) / 6 ≤ 1 - 1 / (6 * (n : ℝ) ^ 2) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hfrac : (1 : ℝ) / (6 * (n : ℝ) ^ 2) ≤ (1 : ℝ) / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    calc
      (5 : ℝ) / 6 ≤ 1 - 1 / (6 * (n : ℝ) ^ 2) := hlow
      _ = (n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 3 / 6) := heq.symm
      _ ≤ (n : ℝ) * s := by
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt hnpos)
  have h3n : 3 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    exact_mod_cast hn3
  have hnum : 3 / (n : ℝ) - 2 * Real.pi * (n : ℝ) * s ≤ -5 / 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hprod : (5 : ℝ) ≤ 2 * Real.pi * ((n : ℝ) * s) := by
      have hB : (0 : ℝ) ≤ (n : ℝ) * s := le_trans (by norm_num) hns
      have hmul : 3 * ((n : ℝ) * s) ≤ Real.pi * ((n : ℝ) * s) :=
        mul_le_mul_of_nonneg_right (le_of_lt hpi) hB
      have hmul3 : (5 : ℝ) / 2 ≤ 3 * ((n : ℝ) * s) := by nlinarith
      nlinarith
    nlinarith
  -- 分母上下界：$0 < 3(3+s) \le 10$。
  have hs_le : s ≤ 1 / (n : ℝ) := Real.sin_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hs_le_third : s ≤ 1 / 3 := by
    have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le
      · norm_num
      · exact_mod_cast hn3
    linarith
  have hden_le : 3 * (3 + s) ≤ 10 := by linarith
  have hden_pos : (0 : ℝ) < 3 * (3 + s) := by
    have h := Real.neg_one_le_sin (1 / (n : ℝ))
    have : s = Real.sin (1 / (n : ℝ)) := rfl
    linarith
  -- 于是 $h(y) - h(x) \le -1/4$，故 $|h(y) - h(x)| \ge 1/4$。
  have hdiff_le :
      (fun x : ℝ => x / (3 + Real.sin x)) y - (fun x : ℝ => x / (3 + Real.sin x)) x
        ≤ -1 / 4 := by
    rw [hdiff, div_le_iff₀ hden_pos]
    have hrhs : (-5 : ℝ) / 2 ≤ -1 / 4 * (3 * (3 + s)) := by linarith
    linarith
  have hneg :
      (fun x : ℝ => x / (3 + Real.sin x)) y - (fun x : ℝ => x / (3 + Real.sin x)) x ≤ 0 := by
    linarith
  have hdist_h :
      (1 : ℝ) / 4 ≤ dist ((fun x : ℝ => x / (3 + Real.sin x)) x)
        ((fun x : ℝ => x / (3 + Real.sin x)) y) := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonpos hneg]
    linarith
  -- 与 $h(y) - h(x)$ 的 $\varepsilon$-$\delta$ 结论矛盾。
  have hlt_h :
      dist ((fun x : ℝ => x / (3 + Real.sin x)) x)
        ((fun x : ℝ => x / (3 + Real.sin x)) y) < (1 : ℝ) / 4 :=
    hδ x (Set.mem_univ _) y (Set.mem_univ _) hdist_xy
  linarith

/-- 第 1-7 题（判断题，答案“错”）：原全称断言不成立，反例为
$I = \mathbb{R}$、$f(x) = x$、$g(x) = 3 + \sin x$。 -/
theorem p1_7 : p1_7_stmt := by
  intro h
  -- 验证 $I = \mathbb{R}$ 是区间。
  have hf : UniformContinuousOn (fun x : ℝ => x) Set.univ :=
    uniformContinuousOn_univ.mpr uniformContinuous_id
  -- $g(x) = 3 + \sin x$ 在 $\mathbb{R}$ 上一致连续：$\sin$ 是 $1$-Lipschitz 的。
  have hsin : UniformContinuous (fun x : ℝ => Real.sin x) :=
    Real.lipschitzWith_sin.uniformContinuous
  have hg : UniformContinuousOn (fun x : ℝ => 3 + Real.sin x) Set.univ := by
    rw [uniformContinuousOn_univ]
    simpa using (uniformContinuous_const (b := (3 : ℝ))).add hsin
  -- 对一切 $x \in \mathbb{R}$ 有 $|3 + \sin x| > 1$。
  have hgt : ∀ x ∈ (Set.univ : Set ℝ), 1 < |3 + Real.sin x| := by
    intro x _
    have h1 : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    have h2 : Real.sin x ≤ 1 := Real.sin_le_one x
    rw [abs_of_pos (by linarith : (0 : ℝ) < 3 + Real.sin x)]
    linarith
  -- 但 $f/g$ 在 $\mathbb{R}$ 上不一致连续，矛盾。
  exact not_uniformContinuousOn_div (h Set.univ (fun x => x) (fun x => 3 + Real.sin x)
    convex_univ hf hg hgt)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_7
