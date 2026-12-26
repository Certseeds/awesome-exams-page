module

public import awesome_exams.ma127.midterm.y2025_spring.p3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p3

@[expose] public section

/-!
# MA127 2025 春 期中 第三题

原题面：若加速度 $\mathbf a(t)=-3\mathbf k$，初始位移为
$\mathbf r(0)=10\mathbf k$，初始速度为 $\mathbf i+\mathbf j$，
求位移函数 $\mathbf r(t)$。

答案：$\mathbf r(t)=(t,\ t,\ 10-\frac32t^2)$
（无答案文件，主代理演算核定）。

形式化约定：
- `a3`,`v3`,`r3` 见 `defs.lean`；
- 命题断言初值条件 `r3 0 = ![0,0,10]`、`v3 0 = ![1,1,0]`
  以及两向量值微分方程 `HasDerivAt r3 (v3 t) t`、
  `HasDerivAt v3 (a3 t) t` 对一切 $t$ 成立；
- 这组初值条件与微分方程唯一确定题面所求位移函数。
-/

/-- 第 3 题：位移函数为 $\mathbf r(t)=(t,t,10-\frac32t^2)$，
它满足题面初值条件与 $\mathbf r'=\mathbf v$、$\mathbf v'=\mathbf a$。 -/
abbrev p3_stmt : Prop :=
  r3 0 = ![0, 0, 10] ∧
    v3 0 = ![1, 1, 0] ∧
    (∀ t : ℝ, HasDerivAt r3 (v3 t) t) ∧
    (∀ t : ℝ, HasDerivAt v3 (a3 t) t)

end

end awesome_exams.ma127.midterm.y2025_spring.p3
