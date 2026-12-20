module

public import awesome_exams.ma117.final.y2020_fall.p1_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-4 题（选择题）

原题面：设 $f(x)$ 在 $(-\infty,+\infty)$ 上二阶可导，$g(x)=(1-x)f(0)+xf(1)$，
则在 $(0,1)$ 上下列哪个命题正确？
(A) 若 $f'(x)>0$ 则 $f(x)>g(x)$
(B) 若 $f'(x)<0$ 则 $f(x)>g(x)$
(C) 若 $f''(x)>0$ 则 $f(x)>g(x)$
(D) 若 $f''(x)<0$ 则 $f(x)>g(x)$

正确选项：(D)。

命题 `p1_4_stmt` 断言选项 (A)(B)(C) 均不成立，而选项 (D) 成立：
若 $f$ 在 $\mathbb{R}$ 上二阶可导，且 $f''(x)<0$ 对所有 $x\in(0,1)$ 成立，
则 $f(x)>g(x)$ 对所有 $x\in(0,1)$ 成立。
-/

/-- 选项 (A)：若 $f'>0$ 于 $(0,1)$，则 $f(x)>g(x)$ 于 $(0,1)$。 -/
abbrev p1_4_optA : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv f x) →
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, g1_4 f x < f x

/-- 选项 (B)：若 $f'<0$ 于 $(0,1)$，则 $f(x)>g(x)$ 于 $(0,1)$。 -/
abbrev p1_4_optB : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x < 0) →
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, g1_4 f x < f x

/-- 选项 (C)：若 $f''>0$ 于 $(0,1)$，则 $f(x)>g(x)$ 于 $(0,1)$。 -/
abbrev p1_4_optC : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv f) x) →
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, g1_4 f x < f x

/-- 选项 (D)：若 $f''<0$ 于 $(0,1)$，则 $f(x)>g(x)$ 于 $(0,1)$。 -/
abbrev p1_4_optD : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) x < 0) →
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, g1_4 f x < f x

/-- 第 1-4 题：选项 (A)(B)(C) 均错，唯有 (D) 正确。 -/
abbrev p1_4_stmt : Prop :=
  ¬ p1_4_optA ∧ ¬ p1_4_optB ∧ ¬ p1_4_optC ∧ p1_4_optD

end

end awesome_exams.ma117.final.y2020_fall.p1_4
