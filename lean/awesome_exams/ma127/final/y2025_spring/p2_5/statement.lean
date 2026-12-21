module

public import awesome_exams.ma127.final.y2025_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_5

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-5

题面：若 $\dfrac{(x+ay)\,dx+y\,dy}{(x+y)^2}$ 是某个函数的全微分，
则 $a=\underline{\quad\quad\quad}$。

独立核算：记
$$P=\frac{x+ay}{(x+y)^2},\qquad Q=\frac{y}{(x+y)^2}.$$
全微分的闭性条件为 $\partial P/\partial y=\partial Q/\partial x$。计算得
$$\frac{\partial P}{\partial y}
 =\frac{a(x+y)-2(x+ay)}{(x+y)^3}
 =\frac{(a-2)x-ay}{(x+y)^3},\qquad
 \frac{\partial Q}{\partial x}=-\frac{2y}{(x+y)^3},$$
故
$$\frac{\partial P}{\partial y}-\frac{\partial Q}{\partial x}
 =\frac{(a-2)(x-y)}{(x+y)^3}.$$
在定义域 $x+y\ne0$ 上取 $x=0,y=1$ 得 $-(a-2)=0$，即 $a=2$。
反之当 $a=2$ 时，取
$$u(x,y)=\ln(x+y)+\frac{x}{x+y}$$
（Lean 中 `Real.log` 在 $x+y\ne0$ 处即 $\ln|x+y|$，在定义域上光滑），
则 $u_x=\dfrac{x+2y}{(x+y)^2}=P$、$u_y=\dfrac{y}{(x+y)^2}=Q$，
故存在 $C^2$ 势函数。因此 $a=2$。
-/

/-- 2-5 题：该微分形式是某个函数全微分当且仅当 $a=2$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ a : ℝ, IsTotalDifferential25 a ↔ a = 2

end

end awesome_exams.ma127.final.y2025_spring.p2_5
