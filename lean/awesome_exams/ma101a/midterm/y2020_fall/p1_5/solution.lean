module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_5

public section

/-!
# 第 1-5 题（判断题，答案“错”）的证明

原全称断言为假。取反例区间 $I = [0, +\infty)$ 与函数
$f(x) = \frac{x}{1+x}$。

- 对 $x, y \ge 0$ 有
  $f(x) - f(y) = \frac{x - y}{(1+x)(1+y)}$，而 $(1+x)(1+y) \ge 1$，
  故 $|f(x) - f(y)| \le |x - y|$；由此 $f$ 在 $I$ 上一致连续。
- 若 $x, y \ge 0$ 且 $f(x) = f(y)$，则 $x(1+y) = y(1+x)$，故 $x = y$；
  即 $f$ 在 $I$ 上单射，反函数存在。
- 令 $y_n = f(n-1) = 1 - \frac{1}{n}$、$z_n = f(2n-1) = 1 - \frac{1}{2n}$
  （$n \ge 1$）。则 $|y_n - z_n| = \frac{1}{2n} \to 0$，而
  $\bigl|\operatorname{invFunOn} f I(y_n) - \operatorname{invFunOn} f I(z_n)\bigr|
  = |(n-1) - (2n-1)| = n \ge 1$。于是对 $\varepsilon = 1$，任何 $\delta > 0$
  都可取充分大的 $n$ 使 $|y_n - z_n| < \delta$ 而像距 $\ge 1$，故反函数在
  $f(I)$ 上不一致连续。
-/

/-- 反例函数 $f(x) = \frac{x}{1+x}$。 -/
private noncomputable def F (x : ℝ) : ℝ := x / (1 + x)

/-- $f$ 在 $I = [0, +\infty)$ 上一致连续：事实上 $f$ 在 $I$ 上以常数 $1$
Lipschitz 连续。 -/
private lemma F_uniformContinuousOn :
    UniformContinuousOn F (Set.Ici (0 : ℝ)) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [Real.dist_eq] at hxy ⊢
  have hDpos : 0 < (1 + x) * (1 + y) := by positivity
  have hD1 : 1 ≤ (1 + x) * (1 + y) := by nlinarith
  have hdiff : F x - F y = (x - y) / ((1 + x) * (1 + y)) := by
    simp only [F]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hDpos]
  have hle : |x - y| / ((1 + x) * (1 + y)) ≤ |x - y| := by
    rw [div_le_iff₀ hDpos]
    nlinarith [abs_nonneg (x - y)]
  linarith

/-- $f$ 在 $I = [0, +\infty)$ 上单射。 -/
private lemma F_injOn : Set.InjOn F (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hx1 : 1 + x ≠ 0 := by positivity
  have hy1 : 1 + y ≠ 0 := by positivity
  simp only [F] at hxy
  have hmul : x * (1 + y) = y * (1 + x) := (div_eq_div_iff hx1 hy1).mp hxy
  linarith

/-- 反函数 `Function.invFunOn F I` 在值域 `F '' I` 上不一致连续。 -/
private lemma F_inv_not_uniformContinuousOn (hinj : Set.InjOn F (Set.Ici (0 : ℝ))) :
    ¬ UniformContinuousOn (Function.invFunOn F (Set.Ici (0 : ℝ))) (F '' Set.Ici (0 : ℝ)) := by
  intro huc
  rw [Metric.uniformContinuousOn_iff] at huc
  -- 取 ε = 1，则存在 δ > 0 使定义域中距离 < δ 的点对像距 < 1。
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 one_pos
  -- 取自然数 n > 1/(2δ)，于是 1/(2n) < δ 且 n ≥ 1。
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * δ))
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have hn1nat : 1 ≤ n := by
    have hn0 : (0 : ℝ) < (n : ℝ) := hnpos
    have : 0 < n := by exact_mod_cast hn0
    omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1nat
  -- 取 y_n = f(n-1)，z_n = f(2n-1)，它们都在值域中。
  set a : ℝ := (n : ℝ) - 1 with ha_def
  set b : ℝ := 2 * (n : ℝ) - 1 with hb_def
  have ha : a ∈ Set.Ici (0 : ℝ) := by
    simp only [Set.mem_Ici, ha_def]; linarith
  have hb : b ∈ Set.Ici (0 : ℝ) := by
    simp only [Set.mem_Ici, hb_def]; linarith
  have hfa_mem : F a ∈ F '' Set.Ici (0 : ℝ) := Set.mem_image_of_mem F ha
  have hfb_mem : F b ∈ F '' Set.Ici (0 : ℝ) := Set.mem_image_of_mem F hb
  -- 计算 F a 与 F b。
  have hFa : F a = ((n : ℝ) - 1) / (n : ℝ) := by
    simp only [F, ha_def]
    have : 1 + ((n : ℝ) - 1) = (n : ℝ) := by ring
    rw [this]
  have hFb : F b = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    simp only [F, hb_def]
    have : 1 + (2 * (n : ℝ) - 1) = 2 * (n : ℝ) := by ring
    rw [this]
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  -- 像点距离 |F a - F b| = 1/(2n)。
  have hdiff : F a - F b = -(1 / (2 * (n : ℝ))) := by
    rw [hFa, hFb]
    field_simp
    ring
  have hdist_ab : dist (F a) (F b) = 1 / (2 * (n : ℝ)) := by
    rw [Real.dist_eq, hdiff, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))]
  -- 由 n > 1/(2δ) 得 1/(2n) < δ，即定义域中两点距离 < δ。
  have hdist_lt : dist (F a) (F b) < δ := by
    rw [hdist_ab]
    have h2δ : 0 < 2 * δ := by positivity
    have hn' : 1 < (n : ℝ) * (2 * δ) := by
      rw [div_lt_iff₀ h2δ] at hn
      exact hn
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    nlinarith
  -- 一致连续性给出像距 < 1，但反函数在这两点的取值分别是 a、b，距离为 n ≥ 1。
  have hcontra : dist (Function.invFunOn F (Set.Ici (0 : ℝ)) (F a))
      (Function.invFunOn F (Set.Ici (0 : ℝ)) (F b)) < 1 :=
    hδ (F a) hfa_mem (F b) hfb_mem hdist_lt
  have hleft := hinj.leftInvOn_invFunOn
  have hla : Function.invFunOn F (Set.Ici (0 : ℝ)) (F a) = a := hleft ha
  have hlb : Function.invFunOn F (Set.Ici (0 : ℝ)) (F b) = b := hleft hb
  rw [hla, hlb] at hcontra
  have hdist_ab' : dist a b = (n : ℝ) := by
    rw [Real.dist_eq, ha_def, hb_def]
    have : (n : ℝ) - 1 - (2 * (n : ℝ) - 1) = -(n : ℝ) := by ring
    rw [this, abs_neg, abs_of_nonneg (le_of_lt hnpos)]
  linarith

/-- 第 1-5 题：原全称断言不成立；反例为 $I = [0, +\infty)$，$f(x) = \frac{x}{1+x}$。 -/
theorem p1_5 : p1_5_stmt := by
  intro h
  exact F_inv_not_uniformContinuousOn F_injOn
    (h (Set.Ici (0 : ℝ)) F (convex_Ici 0) F_uniformContinuousOn F_injOn)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_5
