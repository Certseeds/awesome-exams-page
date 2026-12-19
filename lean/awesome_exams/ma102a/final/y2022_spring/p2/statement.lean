module

public import awesome_exams.ma102a.final.y2022_spring.p2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p2

@[expose] public section

/-!
# MA102a 2022 春 期末 第 2 题（本题满分 12 分）

原题面：设
$$f(x,y)=\frac{xy}{3x^2+2y^2}\quad((x,y)\ne(0,0)),\qquad f(0,0)=0.$$

- 2-1：$f(x,y)$ 于 $(0,0)$ 处是否连续？给出理由．
- 2-2：$\frac{\partial f}{\partial x}(0,0)$ 和 $\frac{\partial f}{\partial y}(0,0)$
  是否存在？如果存在，求出它们的值．

形式化约定：

- `f2` 在 `defs.lean` 中定义，$(0,0)$ 处取 $0$。
- 2-1：命题为 $\neg\mathrm{ContinuousAt}(f, (0,0))$（按 $\mathbb{R}^2$ 的乘积拓扑）。
  理由（沿 $y=0$ 极限为 $0$，沿 $y=x$ 极限为 $1/5$）在证明中给出。
- 2-2：两个偏导数分别定义为单变量函数 $t\mapsto f(t,0)$ 与 $s\mapsto f(0,s)$
  在 $0$ 处的导数；用 `HasDerivAt` 同时陈述存在性与值，结论均为 $0$。
-/

/-- 2-1：$f$ 在 $(0,0)$ 处不连续。 -/
abbrev p2_1_stmt : Prop :=
  ¬ ContinuousAt (fun p : ℝ × ℝ => f2 p.1 p.2) (0, 0)

/-- 2-2：$f$ 在 $(0,0)$ 处两个偏导数都存在且均为 $0$。 -/
abbrev p2_2_stmt : Prop :=
  HasDerivAt (fun t : ℝ => f2 t 0) (0 : ℝ) 0 ∧
    HasDerivAt (fun s : ℝ => f2 0 s) (0 : ℝ) 0

/-- 第 2 题：两个小题的结论同时成立。 -/
abbrev p2_stmt : Prop :=
  p2_1_stmt ∧ p2_2_stmt

end

end awesome_exams.ma102a.final.y2022_spring.p2
