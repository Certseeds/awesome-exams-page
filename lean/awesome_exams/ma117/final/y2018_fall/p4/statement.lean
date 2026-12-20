module

public import awesome_exams.ma117.final.y2018_fall.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第四题（变限积分函数的单调区间）

原题面：Let $f(x)=\int_1^{x^2}(x^2-t)e^{-t^2}\,dt$. Identify the open
intervals on which $f$ is increasing and decreasing.

计算：把被积函数中的 $x^2$ 提出积分号外，
$$f(x)=x^2\int_1^{x^2}e^{-t^2}\,dt-\int_1^{x^2}te^{-t^2}\,dt.$$
由微积分基本定理与链式法则，
$$f'(x)=2x\int_1^{x^2}e^{-t^2}\,dt
  +x^2e^{-x^4}\cdot 2x-x^2e^{-x^4}\cdot 2x
  =2x\int_1^{x^2}e^{-t^2}\,dt.$$
令 $I(x)=\int_1^{x^2}e^{-t^2}\,dt$。因被积函数 $e^{-t^2}>0$，故
$I(x)>0\iff x^2>1$，$I(x)<0\iff x^2<1$，且 $I(\pm1)=0$。于是
- $x<-1$：$2x<0$、$I(x)>0$，故 $f'(x)<0$，$f$ 递减；
- $-1<x<0$：$2x<0$、$I(x)<0$，故 $f'(x)>0$，$f$ 递增；
- $0<x<1$：$2x>0$、$I(x)<0$，故 $f'(x)<0$，$f$ 递减；
- $x>1$：$2x>0$、$I(x)>0$，故 $f'(x)>0$，$f$ 递增。

因此 $f$ 在 $(-1,0)$ 与 $(1,+\infty)$ 上递增，在 $(-\infty,-1)$ 与 $(0,1)$
上递减。

形式化约定：

- 函数 $f$ 定义在 `defs.lean` 中；
- 命题第一部分断言对一切 $x$ 有
  `HasDerivAt f (2 * x * ∫ t in 1..x^2, exp(-t^2)) x`；
- “在开区间上递增/递减”用 `StrictMonoOn` / `StrictAntiOn` 精确表达：
  递增区间为 `Set.Ioo (-1) 0` 与 `Set.Ioi 1`，递减区间为 `Set.Iio (-1)` 与
  `Set.Ioo 0 1`（区间均在 ℝ 中理解）。
-/

/-- 第 4 题：$f'(x)=2x\int_1^{x^2}e^{-t^2}\,dt$，且 $f$ 在 $(-1,0)$、$(1,+\infty)$
严格递增，在 $(-\infty,-1)$、$(0,1)$ 严格递减。 -/
abbrev p4_stmt : Prop :=
  (∀ x : ℝ,
      HasDerivAt f
        (2 * x * (∫ t in (1 : ℝ)..(x ^ 2), Real.exp (-(t ^ 2)))) x) ∧
  StrictMonoOn f (Set.Ioo (-1 : ℝ) 0) ∧
  StrictMonoOn f (Set.Ioi (1 : ℝ)) ∧
  StrictAntiOn f (Set.Iio (-1 : ℝ)) ∧
  StrictAntiOn f (Set.Ioo (0 : ℝ) 1)

end

end awesome_exams.ma117.final.y2018_fall.p4
