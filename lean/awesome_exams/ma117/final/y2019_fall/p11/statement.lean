module

public import awesome_exams.ma117.final.y2019_fall.p11.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p11

@[expose] public section

/-!
# 第 11 题（单调性与凹凸区间）

题面：$f$ 可微，$f'(x)>0$ 于 $(0,+\infty)$，
$F(x)=\int_{1/x}^{1}x f(u)\,du+\int_{1}^{1/x}\frac{f(u)}{u^2}\,du$。
(11-1) 求 $F$ 递增、递减的开区间；
(11-2) 求 $y=F(x)$ 图像向上凹、向下凹的开区间。

由 `defs.lean` 的计算：$F'>0$ 于 $(0,1)$ 与 $(1,\infty)$，$F'(1)=0$，
故 $F$ 在 $(0,\infty)$ 上严格递增（无递减开区间）；
$F''>0$ 于 $(1,\infty)$、$F''<0$ 于 $(0,1)$，故图像在 $(1,\infty)$
严格凸（向上凹）、在 $(0,1)$ 严格凹（向下凹）。
-/

/-- 第 11-1 题命题：在题设下 $F$ 在 $(0,\infty)$ 上严格递增，
且 $F'>0$ 于 $(0,1)$ 与 $(1,\infty)$，$F'(1)=0$；
因此不存在 $F$ 递减的开区间。 -/
abbrev p11_1_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) →
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) →
    StrictMonoOn (F f) (Set.Ioi (0 : ℝ)) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (F f) x) ∧
      (∀ x ∈ Set.Ioi (1 : ℝ), 0 < deriv (F f) x) ∧
      deriv (F f) 1 = 0

/-- 第 11-2 题命题：在题设下 $y=F(x)$ 的图像在 $(1,\infty)$ 上严格凸
（向上凹）、在 $(0,1)$ 上严格凹（向下凹），且
$F''>0$ 于 $(1,\infty)$，$F''<0$ 于 $(0,1)$，$F''(1)=0$。 -/
abbrev p11_2_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) →
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) →
    StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (F f) ∧
      StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (F f) ∧
      (∀ x ∈ Set.Ioi (1 : ℝ), 0 < deriv (deriv (F f)) x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (F f)) x < 0) ∧
      deriv (deriv (F f)) 1 = 0

/-- 第 11 题：两个小问的结论同时成立。 -/
abbrev p11_stmt : Prop :=
  p11_1_stmt ∧ p11_2_stmt

end

end awesome_exams.ma117.final.y2019_fall.p11
