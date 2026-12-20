module

public import awesome_exams.ma117.final.y2022_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_3

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-3 题（填空题）

原题面：用 Euler 法求微分方程 $y'=1+xy$，$y(0)=1$ 的近似解，
取 $dx=0.5$，从 $x_0=0,y_0=1$ 出发，则 $y_2=\underline{\quad\quad\quad}$。

答案：$y_2=\dfrac{19}{8}=2.375$，对应 $x_2=1$。

命题 `p2_3_stmt` 用 `defs.lean` 中的 Euler 递推迭代两步，断言
$(x_2,y_2)=(1,19/8)$，忠实体现题面过程：
$(0,1)\mapsto(\frac12,\frac32)\mapsto(1,\frac{19}{8})$。
-/

/-- 第 2-3 题：Euler 法取步长 $1/2$ 迭代两步得 $(x_2,y_2)=(1,19/8)$。 -/
abbrev p2_3_stmt : Prop :=
  Nat.iterate (eulerStep2_3 (1 / 2)) 2 ((0 : ℝ), (1 : ℝ)) =
    ((1 : ℝ), (19 / 8 : ℝ))

end

end awesome_exams.ma117.final.y2022_fall.p2_3
