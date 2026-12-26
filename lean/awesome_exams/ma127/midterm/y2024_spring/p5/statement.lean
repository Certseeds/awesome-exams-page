module

public import awesome_exams.ma127.midterm.y2024_spring.p5.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p5

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2024 春 期中 第五题

原题面：有曲线 $r=1-\cos\theta,\ 0\le\theta\le\pi$，将其绕 $x$ 轴
旋转形成旋转面 $S$，求旋转面 $S$ 的面积。

答案：$\dfrac{32\pi}{5}$。由
$$x=r\cos\theta,\qquad y=r\sin\theta=(1-\cos\theta)\sin\theta,$$
$$ds=\sqrt{r^2+(r')^2}\,d\theta
 =\sqrt{(1-\cos\theta)^2+\sin^2\theta}\,d\theta,$$
$$S=\int_0^\pi2\pi y\,ds
 =\int_0^\pi2\pi(1-\cos\theta)\sin\theta
   \sqrt{(1-\cos\theta)^2+\sin^2\theta}\,d\theta
 =\frac{32\pi}{5}.$$

形式化约定：
- `r5` 见 `defs.lean`；
- 命题直接用区间积分 `∫ θ in (0)..π` 断言上述面积公式的值为
  $32\pi/5$；被积函数中 $y=r\sin\theta$、$ds/d\theta$ 按平方和开根写出，
  不预先化简 $\sqrt{2-2\cos\theta}=2\sin(\theta/2)$。
-/

/-- 第 5 题：曲线 $r=1-\cos\theta$（$0\le\theta\le\pi$）绕 $x$ 轴
旋转所得旋转面的面积为 $\dfrac{32\pi}{5}$。 -/
abbrev p5_stmt : Prop :=
  ∫ θ in (0 : ℝ)..(Real.pi),
    2 * Real.pi * (r5 θ * Real.sin θ) *
      Real.sqrt ((r5 θ) ^ 2 + (Real.sin θ) ^ 2) =
    32 * Real.pi / 5

end

end awesome_exams.ma127.midterm.y2024_spring.p5
