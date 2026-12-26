module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import awesome_exams.ma102a.midterm.y2023_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p7

@[expose] public section

/-!
# MA102a 2023 春 期中 第七题

原题面：
设 $f(x, y) = \frac{x^{3} y}{x^{6}+y^{2}}$（$(x,y)\neq(0,0)$），在原点处 $f(0,0)=0$。
试证明：$f(x, y)$ 于 $(0,0)$ 处沿任何方向的方向导数皆存在并且相等，
但 $f(x, y)$ 于 $(0,0)$ 处不连续。

参考答案核对：
- 沿任意非零方向向量 $u = (u_1, u_2) \neq (0,0)$，射线函数
  $t \mapsto f(t u_1, t u_2)$ 在 $t = 0$ 处的导数存在且等于 $0$。
  （$t = 0$ 时射线函数值为 $f(0,0)$，故 `HasDerivAt ... 0 0` 即差商极限为 $0$。）
- 沿曲线 $y = x^3$ 有 $f(x, x^3) = \frac12 \not\to 0 = f(0,0)$，
  故 $f$ 在 $(0,0)$ 处不连续。
-/

/-- 第七题第一部分：对任意非零方向向量 $u \neq (0,0)$，$f$ 在原点处沿 $u$ 的
方向导数存在且共同等于 $0$（即射线函数 $t \mapsto f(t u_1, t u_2)$
在 $t=0$ 处导数为 $0$）。 -/
abbrev p7_dir_stmt : Prop :=
  ∀ u : ℝ × ℝ, u ≠ (0, 0) →
    HasDerivAt (fun t : ℝ => f (t * u.1, t * u.2)) 0 0

/-- 第七题第二部分：$f$ 在原点 $(0,0)$ 处不连续。 -/
abbrev p7_not_cont_stmt : Prop :=
  ¬ ContinuousAt f (0, 0)

/-- 第七题总命题：方向导数皆存在且相等（共同值为 $0$）
与在原点不连续的合取。 -/
abbrev p7_stmt : Prop :=
  p7_dir_stmt ∧ p7_not_cont_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p7
