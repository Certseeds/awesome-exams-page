module

public import awesome_exams.ma127.final.y2019_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-2

原题面：累次积分
$$\int_0^{\pi/2}\int_0^{\cos\theta}
  f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$$
可以写成下列哪一个？
- (A) $\displaystyle\int_0^1\int_0^{\sqrt{y-y^2}}f(x,y)\,dx\,dy$；
- (B) $\displaystyle\int_0^1\int_0^{\sqrt{1-y^2}}f(x,y)\,dx\,dy$；
- (C) $\displaystyle\int_0^1\int_0^1 f(x,y)\,dy\,dx$；
- (D) $\displaystyle\int_0^1\int_0^{\sqrt{x-x^2}}f(x,y)\,dy\,dx$。

答案：**(D)**。

极坐标区域 $\{0\le\theta\le\pi/2,\ 0\le r\le\cos\theta\}$ 满足
$r=\cos\theta\iff x^2+y^2=x$（第一象限），即
$0\le x\le1,\ 0\le y\le\sqrt{x-x^2}$。

形式化约定：
- `polarIntegral2_2` 与选项 (A)–(D) 对应的 `cartesianAIntegral2_2`、`cartesianBIntegral2_2`、
  `cartesianCIntegral2_2`、`cartesianDIntegral2_2` 定义在 `defs.lean`；
- 命题断言：对任意连续函数 $f$ 题面极坐标累次积分等于选项 (D)，且分别存在连续函数使之
  不等于选项 (A)、(B)、(C)；
- 积分均按 Mathlib 的区间积分理解。
-/

/-- 第 2-2 题（正确选项 D，并排除 A/B/C）：对任意连续 $f$，题面极坐标累次积分等于
$\int_0^1\int_0^{\sqrt{x-x^2}}f(x,y)\,dy\,dx$，且分别存在连续反例排除 (A)、(B)、(C)。 -/
abbrev p2_2_stmt : Prop :=
  (∀ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) →
    polarIntegral2_2 f = cartesianDIntegral2_2 f) ∧
  (∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
    polarIntegral2_2 f ≠ cartesianAIntegral2_2 f) ∧
  (∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
    polarIntegral2_2 f ≠ cartesianBIntegral2_2 f) ∧
  (∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
    polarIntegral2_2 f ≠ cartesianCIntegral2_2 f)

end

end awesome_exams.ma127.final.y2019_spring.p2_2
