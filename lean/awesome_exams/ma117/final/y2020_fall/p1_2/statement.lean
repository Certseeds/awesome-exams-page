module

public import awesome_exams.ma117.final.y2020_fall.p1_2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-2 题（选择题）

原题面：若 $f(x)$ 在 $(-\infty,+\infty)$ 上连续，则下列哪个命题是错误的？
(A) $\int_0^1 f(x)\,dx=\int_0^1 f(t)\,dt$
(B) $\int_0^1 f(x)\,dx=\int_0^1 f(\sin x)\,d(\sin x)$
(C) $d\left(\int_0^x f(t)\,dt\right)=f(x)\,dx$
(D) $d\left(\int_0^{x^2} f(t)\,dt\right)=f(x^2)\,d(x^2)$

正确选项：(B)（错误的命题）。

形式化说明：
- (A) 写成哑变量等式；
- (B) 写成“存在连续 $f$ 使 $\int_0^1 f(x)\,dx\ne\int_0^1 f(\sin x)\cos x\,dx$”，
  从而 (B) 不是恒等式；例如 $f\equiv1$ 时右端为 $\sin 1\ne1$；
- (C)(D) 中的微分等式按导数等式理解：
  `deriv (fun y => ∫ t in 0..y, f t) x = f x`，以及
  `deriv (fun y => ∫ t in 0..y^2, f t) x = f (x^2) * 2x`（连续 $f$ 时由微积分基本定理与链式法则成立）。
-/

/-- 第 1-2 题：错误的选项是 (B)；形式上断言 (A)(C)(D) 恒成立，而 (B) 有连续反例。 -/
abbrev p1_2_stmt : Prop :=
  (∀ f : ℝ → ℝ, Continuous f →
      (∫ x in (0 : ℝ)..1, f x) = ∫ t in (0 : ℝ)..1, f t) ∧
  (∃ f : ℝ → ℝ, Continuous f ∧ int01 f ≠ intSinSub f) ∧
  (∀ f : ℝ → ℝ, Continuous f → ∀ x : ℝ,
      deriv (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) x = f x) ∧
  (∀ f : ℝ → ℝ, Continuous f → ∀ x : ℝ,
      deriv (fun y : ℝ => ∫ t in (0 : ℝ)..(y ^ 2), f t) x = f (x ^ 2) * (2 * x))

end

end awesome_exams.ma117.final.y2020_fall.p1_2
