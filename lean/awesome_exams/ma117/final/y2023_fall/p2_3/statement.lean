module

public import awesome_exams.ma117.final.y2023_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_3

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-3

原题面：若一条通过原点的直线与曲线 $y=a^x$（$a\ne1$）相切，
则该直线的斜率是 $\underline{\quad\quad\quad}$。

答案：$e\ln a$。

计算：按实数指数函数约定取 $a>0$。设切点为 $(x_0,a^{x_0})$，
切线过原点且斜率为 $m$，则
$$m=a^{x_0}\ln a,\qquad a^{x_0}=m x_0.$$
代入第一式得 $a^{x_0}=x_0 a^{x_0}\ln a$。因 $a^{x_0}>0$ 且 $a\ne1$
（故 $\ln a\ne0$），得 $x_0=\dfrac1{\ln a}$，从而
$$m=a^{1/\ln a}\ln a=e\ln a.$$
因此过原点的切线的斜率必为 $e\ln a$（且这样的切线确实存在，
切点横坐标为 $1/\ln a$）。

形式化约定：
- 曲线定义在 `defs.lean` 的 `curve2_3 a x = Real.rpow a x` 中；
- 参数条件显式写作 `0 < a` 与 `a ≠ 1`（$a\le0$ 时实指数函数无实值定义，
  题面仅写 $a\ne1$；$a=1$ 时曲线为水平直线 $y=1$，无过原点的切线）；
- “过原点的直线 $y=mx$ 与曲线相切”定义为
  `HasOriginTangent2_3 a m`：存在切点 $x_0$ 使
  `HasDerivAt (curve2_3 a) m x₀` 且 `curve2_3 a x₀ = m * x₀`；
- 命题断言对每个满足 $a>0$、$a\ne1$ 的参数，斜率 $m$ 恰为 $e\ln a$，
  即 `HasOriginTangent2_3 a m ↔ m = Real.exp 1 * Real.log a`。
-/

/-- 第 2-3 题：对 $a>0$、$a\ne1$，过原点的切线斜率恰为 $e\ln a$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a : ℝ, 0 < a → a ≠ 1 →
    ∀ m : ℝ,
      HasOriginTangent2_3 a m ↔ m = Real.exp 1 * Real.log a

end

end awesome_exams.ma117.final.y2023_fall.p2_3
