module

public import awesome_exams.ma212.final.y2021_fall.p1_1.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-1

原题面：设随机变量 $X$ 的概率密度为 $f(x)$，且 $f(-x)=f(x)$，$F(x)$ 是 $X$ 的
分布函数，则对任意实数 $a>0$ 有（ ）。
(A) $F(-a)=1-\int_0^a f(x)\,dx$；
(B) $F(-a)=\frac12-\int_0^a f(x)\,dx$；
(C) $F(-a)=F(a)$；
(D) $F(-a)=2F(a)-1$。

独立核算与答案：由 $f$ 偶对称且 $\int_{\mathbb R} f(x)\,dx=1$，
得 $\int_0^{+\infty}f(x)\,dx=\frac12$。又
$$F(-a)=\int_{-\infty}^{-a}f(x)\,dx=\int_a^{+\infty}f(x)\,dx
=\frac12-\int_0^a f(x)\,dx,$$
故正确选项为 (B)。命题 `p1_1_stmt` 断言这一恒等式对任意给定的实值偶对称
概率密度与任意 $a>0$ 成立。
-/

/-- 1-1 题（选项 (B) 并排除错项 (A)、(C)、(D)）：对任意实值偶对称概率密度 $f$ 与任意 $a>0$，
其分布函数满足 $F(-a)=\frac12-\int_0^a f(x)\,dx$，且其余三个等式均不恒成立。 -/
abbrev p1_1_stmt : Prop :=
  (∀ (f : ℝ → ℝ), Measurable f → (∀ x : ℝ, 0 ≤ f x) →
    (∀ x : ℝ, f (-x) = f x) → Integrable f volume →
    (∫ x : ℝ, f x = 1) →
    ∀ a : ℝ, 0 < a →
      ProbabilityTheory.cdf (densityMeasure f) (-a) =
        (1 : ℝ) / 2 - ∫ x in (0 : ℝ)..a, f x) ∧
  (∃ (f : ℝ → ℝ) (a : ℝ), Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
    (∀ x : ℝ, f (-x) = f x) ∧ Integrable f volume ∧
    (∫ x : ℝ, f x = 1) ∧ 0 < a ∧
      ProbabilityTheory.cdf (densityMeasure f) (-a) ≠
        1 - ∫ x in (0 : ℝ)..a, f x ∧
      ProbabilityTheory.cdf (densityMeasure f) (-a) ≠
        ProbabilityTheory.cdf (densityMeasure f) a ∧
      ProbabilityTheory.cdf (densityMeasure f) (-a) ≠
        2 * ProbabilityTheory.cdf (densityMeasure f) a - 1)

end

end awesome_exams.ma212.final.y2021_fall.p1_1
