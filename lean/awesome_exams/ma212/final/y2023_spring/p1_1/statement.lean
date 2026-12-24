module

public import awesome_exams.ma212.final.y2023_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_1

open Filter Topology

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-1

原题面：设连续随机变量 $X$ 的累积分布函数为
$$F(x)=\begin{cases}
a, & x\le 1,\\
b x\ln x+c x+d, & 1<x<e,\\
d, & x\ge e,
\end{cases}$$
求 $a,b,c,d$ 的值。

选项：
A. $a=0,\ b=1,\ c=-1,\ d=1$；
B. $a=1,\ b=-1,\ c=1,\ d=0$；
C. $a=0,\ b=-1,\ c=1,\ d=1$；
D. $a=0,\ b=1,\ c=1,\ d=1$。

独立计算：连续型随机变量的分布函数 $F$ 满足
$F(-\infty)=0,\ F(+\infty)=1$，且在 $x=1,e$ 处连续。
- $x\le1$ 时 $F=a$，故 $a=0$；
- $x\ge e$ 时 $F=d$，故 $d=1$；
- 在 $x=1$ 处右极限为 $b\cdot1\ln1+c\cdot1+d=c+1$，须等于 $F(1)=a=0$，得 $c=-1$；
- 在 $x=e$ 处左极限为 $b e\ln e+c e+d=b e-e+1$，须等于 $F(e)=d=1$，得 $b=1$。

故 $(a,b,c,d)=(0,1,-1,1)$，选 A。
-/

/-- 1-1 题：若给定分段函数是连续型随机变量的分布函数，
则 $a=0,\ b=1,\ c=-1,\ d=1$（对应选项 A）。 -/
abbrev p1_1_stmt : Prop :=
  ∀ a b c d : ℝ,
    IsCDFContinuous11 (cdf11 a b c d) →
      a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 1

end

end awesome_exams.ma212.final.y2023_spring.p1_1
