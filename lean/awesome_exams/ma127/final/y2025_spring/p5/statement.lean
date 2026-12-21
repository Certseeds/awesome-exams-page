module

public import awesome_exams.ma127.final.y2025_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p5

@[expose] public section

/-!
# MA127 2025 春 期末 第五题

题面：求函数 $f(x,y)=xe^{-\frac{x^2+y^2}{2}}$ 的所有局部极值。

独立核算：
$$f_x=(1-x^2)e^{-(x^2+y^2)/2},\qquad
  f_y=-xy\,e^{-(x^2+y^2)/2}.$$
驻点满足 $x=\pm1$ 且 $xy=0$，故仅有 $(1,0)$ 与 $(-1,0)$。
二阶偏导为
$$f_{xx}=(x^3-3x)e^{-(x^2+y^2)/2},\quad
  f_{xy}=(x^2-1)y e^{-(x^2+y^2)/2},\quad
  f_{yy}=x(y^2-1)e^{-(x^2+y^2)/2}.$$
- 在 $(1,0)$：$f_{xx}=-2e^{-1/2}<0$，$f_{yy}=-e^{-1/2}<0$，$f_{xy}=0$，
  $f_{xx}f_{yy}-f_{xy}^2=2e^{-1}>0$，故为严格局部极大值点，
  极大值 $f(1,0)=e^{-1/2}$。
- 在 $(-1,0)$：$f_{xx}=2e^{-1/2}>0$，$f_{yy}=e^{-1/2}>0$，$f_{xy}=0$，
  $f_{xx}f_{yy}-f_{xy}^2=2e^{-1}>0$，故为严格局部极小值点，
  极小值 $f(-1,0)=-e^{-1/2}$。

故 $f$ 唯一的局部极大值点为 $(1,0)$（极大值 $e^{-1/2}$），
唯一的局部极小值点为 $(-1,0)$（极小值 $-e^{-1/2}$），无其他局部极值。

参考答案说明：其结尾总结与此一致，但中间过程有笔误：
在 $(1,0)$ 处误写为“local minimum”（应为 local maximum）；
在 $(-1,0)$ 处误写 $f_{xx}=-2e^{-1/2}, f_{yy}=-e^{-1/2}$（实为 $+2e^{-1/2}$ 与
$+e^{-1/2}$）。本命题采用独立核算结果。
-/

/-- 第五题：$f$ 唯一的局部极大值点为 $(1,0)$（极大值 $e^{-1/2}$），
唯一的局部极小值点为 $(-1,0)$（极小值 $-e^{-1/2}$）。 -/
abbrev p5_stmt : Prop :=
  (∀ p : ℝ × ℝ, IsLocalMax f5 p ↔ p = ((1 : ℝ), (0 : ℝ))) ∧
    (∀ p : ℝ × ℝ, IsLocalMin f5 p ↔ p = ((-1 : ℝ), (0 : ℝ))) ∧
      f5 ((1 : ℝ), (0 : ℝ)) = Real.exp (-(1 : ℝ) / 2) ∧
        f5 ((-1 : ℝ), (0 : ℝ)) = -Real.exp (-(1 : ℝ) / 2)

end

end awesome_exams.ma127.final.y2025_spring.p5
