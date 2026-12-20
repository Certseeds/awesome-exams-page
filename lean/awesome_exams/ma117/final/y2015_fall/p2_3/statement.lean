module

public import awesome_exams.ma117.final.y2015_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2015 秋 期末 填空题 2-3

原题面：曲线 $y=\dfrac{1+x}{1-e^{-x}}$ 的水平渐近线方程为
$\underline{\quad\quad\quad}$，竖直渐近线方程为 $\underline{\quad\quad\quad}$。

答案：水平渐近线 $y=0$；竖直渐近线 $x=0$。

计算：
- 当 $x\to+\infty$ 时，$e^{-x}\to0$，$y\sim x+1\to+\infty$，无有限水平渐近线；
- 当 $x\to-\infty$ 时，令 $t=-x\to+\infty$，
  $$y(-t)=\frac{1-t}{1-e^t}\sim\frac{-t}{-e^t}=t e^{-t}\to0,$$
  故水平渐近线为 $y=0$；
- 分母 $1-e^{-x}=0\iff x=0$，且 $x=0$ 时分子 $1+x=1\ne0$；
  当 $x\to0^+$ 时分母 $\sim x>0$、分子 $\to1$，故 $y\to+\infty$；
  当 $x\to0^-$ 时分母 $<0$，故 $y\to-\infty$。因此竖直渐近线为 $x=0$。

形式化约定：
- 曲线定义在 `defs.lean` 的 `curve23`；
- 水平渐近线 $y=0$ 写成 `Tendsto curve23 atBot (𝓝 0)`（对应 $x\to-\infty$），同时用
  `Tendsto curve23 atTop atTop` 排除 $x\to+\infty$ 方向存在水平渐近线；
- 竖直渐近线 $x=0$ 写成两个单侧无穷极限：
  `Tendsto curve23 (𝓝[>] 0) atTop` 与 `Tendsto curve23 (𝓝[<] 0) atBot`，同时用
  `∀ x₀ : ℝ, x₀ ≠ 0 → ContinuousAt curve23 x₀` 排除 $x_0\ne 0$ 处的竖直渐近线。
-/

/-- 第 2-3 题：曲线 $y=(1+x)/(1-e^{-x})$ 的唯一水平渐近线为 $y=0$（$x\to-\infty$
趋于 $0$，$x\to+\infty$ 趋于 $+\infty$），唯一竖直渐近线为 $x=0$（右侧趋于
$+\infty$，左侧趋于 $-\infty$，在所有 $x_0\ne 0$ 处连续）。 -/
abbrev p2_3_stmt : Prop :=
  Tendsto curve23 atBot (𝓝 0) ∧
    Tendsto curve23 atTop atTop ∧
    Tendsto curve23 (𝓝[>] 0) atTop ∧
    Tendsto curve23 (𝓝[<] 0) atBot ∧
    (∀ x₀ : ℝ, x₀ ≠ 0 → ContinuousAt curve23 x₀)

end

end awesome_exams.ma117.final.y2015_fall.p2_3
