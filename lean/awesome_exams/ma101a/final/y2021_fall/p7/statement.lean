module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p7

open Filter
open MeasureTheory
open scoped intervalIntegral Topology

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 7 题（Gronwall 不等式）

原题面：设 $a,b$ 是大于 $0$ 的常数，函数 $f$ 在 $[0,\infty)$ 上连续，且满足不等式
$$f(x)\le a+b\int_0^x f(x)\,dx,\quad \forall x\ge0,$$
证明对于所有的 $x\ge0$，$f(x)\le a e^{bx}$。

形式化说明：题面积分中的积分变量写成 $f(x)\,dx$，这是哑变量笔误；按标准意义与
Gronwall 不等式应为 $\int_0^x f(t)\,dt$（若字面理解为 $\int_0^x f(x)\,dt=x f(x)$，
原结论不成立）。这里按标准 Gronwall 形式形式化为
`f x ≤ a + b * ∫ t in (0 : ℝ)..x, f t`。
另外 $f$ 在 $[0,\infty)$ 上连续写作 `ContinuousOn f (Set.Ici 0)`，$a>0,b>0$ 显式保留。
-/

/-- 第 7 题（Gronwall 不等式）：若 $f$ 在 $[0,\infty)$ 连续，$a,b>0$，且
$f(x)\le a+b\int_0^x f(t)\,dt$，则 $f(x)\le a e^{bx}$（$x\ge0$）。 -/
abbrev p7_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), 0 < a → 0 < b →
    ContinuousOn f (Set.Ici (0 : ℝ)) →
    (∀ x : ℝ, 0 ≤ x → f x ≤ a + b * ∫ t in (0 : ℝ)..x, f t) →
    ∀ x : ℝ, 0 ≤ x → f x ≤ a * Real.exp (b * x)

end

end awesome_exams.ma101a.final.y2021_fall.p7
