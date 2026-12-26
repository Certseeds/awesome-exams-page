module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_1

@[expose] public section

/-!
# MA127 2023 春 期中 填空题 2-1

原题面：极坐标方程 $r=\csc\theta\,e^{r\cos\theta}$ 的等价直角坐标方程
为 $\underline{\quad\quad\quad}$。

答案：$y=e^x$。由 $\csc\theta=1/\sin\theta$ 得
$r\sin\theta=e^{r\cos\theta}$；又 $x=r\cos\theta$、$y=r\sin\theta$，
故 $y=e^x$。

形式化约定：
- 命题对任意实数 $r,\theta,x,y$，在 $x=r\cos\theta$、$y=r\sin\theta$
  且 $\sin\theta\ne0$ 的条件下，断言
  $r=\csc\theta\,e^{r\cos\theta}$ 与 $y=e^x$ 等价；
- $\sin\theta\ne0$ 保证可乘以/除以 $\sin\theta$。
-/

/-- 第 2-1 题：极坐标方程 $r=\csc\theta\,e^{r\cos\theta}$
等价于直角坐标方程 $y=e^x$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ r θ x y : ℝ,
    x = r * Real.cos θ →
    y = r * Real.sin θ →
    Real.sin θ ≠ 0 →
    (r = (1 / Real.sin θ) * Real.exp (r * Real.cos θ) ↔ y = Real.exp x)

end

end awesome_exams.ma127.midterm.y2023_spring.p2_1
