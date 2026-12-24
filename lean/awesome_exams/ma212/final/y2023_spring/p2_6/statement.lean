module

public import awesome_exams.ma212.final.y2023_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-6

原题面：设 $(X,Y)$ 为从方形区域 $0\le X\le2,\ 0\le Y\le2$ 内随机均匀抽取的
一点，令 $Z=\max\{X,Y\}$，则 $Z$ 的累积分布函数在 $1$ 处的值
$F_Z(1)=\underline{\quad\quad\quad}$。

独立计算：$(X,Y)$ 在面积 $4$ 的正方形上均匀分布，故事件区域内各点的概率密度
为 $1/4$。$Z\le1$ 当且仅当 $X\le1$ 且 $Y\le1$，对应区域为
$[0,1]\times[0,1]$，面积 $1$。因此
$$F_Z(1)=P(Z\le1)=P(X\le1,Y\le1)=\frac{1}{4}.$$
答案：$\frac14$。
-/

/-- 2-6 题：均匀分布在 $[0,2]^2$ 上的 $(X,Y)$，其 $Z=\max(X,Y)$ 满足 $F_Z(1)=1/4$。 -/
abbrev p2_6_stmt : Prop :=
  IsProbabilityMeasure squareMeasure26 ∧ cdfZ26 1 = 1 / 4

end

end awesome_exams.ma212.final.y2023_spring.p2_6
