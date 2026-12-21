module

public import awesome_exams.ma127.final.y2023_fall.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p2

@[expose] public section

/-!
# MA127 2023 秋 期末 第二题

题面：设
$f(x,y)=\frac{2x+1}{x^2+y^2}\sin(x^2+y^2)$（$(x,y)\ne(0,0)$），
$f(0,0)=1$。判断 $f$ 在原点是否连续。

独立核算：令 $r^2=x^2+y^2\to0^+$，则
$$\frac{\sin(x^2+y^2)}{x^2+y^2}=\frac{\sin r^2}{r^2}\longrightarrow 1,
  \qquad 2x+1\longrightarrow 1,$$
故 $\lim_{(x,y)\to(0,0)}f(x,y)=1=f(0,0)$。
因此 $f$ 在原点连续。
-/

/-- 第二题：$f(0,0)=1$ 且 $f$ 在原点连续（在原点的极限为 $1$）。 -/
abbrev p2_stmt : Prop :=
  ContinuousAt f2 ((0 : ℝ), (0 : ℝ)) ∧
    f2 ((0 : ℝ), (0 : ℝ)) = 1

end

end awesome_exams.ma127.final.y2023_fall.p2
