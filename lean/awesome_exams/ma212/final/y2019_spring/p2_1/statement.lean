module

public import awesome_exams.ma212.final.y2019_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_1

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-1

原题面：设两个独立的随机变量 $X$ 和 $Y$ 服从正态分布 $N(1,1)$，
则 $D(XY)=\underline{\quad\quad\quad}$。

独立计算与答案：**$3$**。

$X,Y$ 独立同分布，$E(X)=E(Y)=1$，$D(X)=D(Y)=1$，故
$E(X^2)=D(X)+(E X)^2=2$，同理 $E(Y^2)=2$。由独立性：
$$E(XY)=E(X)E(Y)=1,$$
$$E(X^2Y^2)=E(X^2)E(Y^2)=2\cdot2=4,$$
$$D(XY)=E(X^2Y^2)-(E(XY))^2=4-1=3.$$
（独立正态变量的乘积的方差也可由
$D(XY)=D(X)D(Y)+(EX)^2D(Y)+(EY)^2D(X)=1+1+1=3$ 得到。）

形式化命题 `p2_1_stmt` 断言在联合分布 `normalPair11` 下，
`productXY` 的 `variance` 等于 $3$。
-/

/-- 第 2-1 题：$D(XY)=3$。 -/
abbrev p2_1_stmt : Prop :=
  ProbabilityTheory.variance productXY normalPair11 = 3

end

end awesome_exams.ma212.final.y2019_spring.p2_1
