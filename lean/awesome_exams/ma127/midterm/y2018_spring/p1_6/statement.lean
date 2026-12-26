module

public import awesome_exams.ma127.midterm.y2018_spring.p1_6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_6

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-6

原题面：若 $f(x,y)$ 及偏导 $f_x,f_y,f_{xy},f_{yx}$ 在包含 $(a,b)$ 的
某个开区域内都有定义，则 $f_{xy}(a,b)=f_{yx}(a,b)$。

答案：**错**。混合偏导相等还需二阶混合偏导连续（Clairaut/Schwarz 定理的
连续性条件不可省）。反例为 `f16`：
四个偏导在 $\mathbb R^2$ 上处处存在，但在原点
$$f_{xy}(0,0)=-1,\qquad f_{yx}(0,0)=1,$$
二者不相等（沿坐标轴计算得 $f_x(0,y)=-y$、$f_y(x,0)=x$）。

形式化约定：
- `f16`、`mixedXY`、`mixedYX`、`HasAllPartialsAt` 见 `defs.lean`；
- 命题断言反例满足原断言的全部假设（全平面四个偏导处处存在），
  且两混合偏导在原点不相等；因此原全称断言为假。
-/

/-- 第 1-6 题（判断为假）：反例 `f16` 在全平面四个偏导处处存在，
但在原点 $f_{xy}\ne f_{yx}$。 -/
abbrev p1_6_stmt : Prop :=
  (∀ x y : ℝ, HasAllPartialsAt f16 x y) ∧
    mixedXY f16 0 0 ≠ mixedYX f16 0 0

end

end awesome_exams.ma127.midterm.y2018_spring.p1_6
