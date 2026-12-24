module

public import awesome_exams.ma212.final.y2019_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_4

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-4

原题面：设随机变量 $X\sim N(0,1)$，对于给定的 $\alpha\ (0<\alpha<1)$，
数 $Z_\alpha$ 满足 $P(X>Z_\alpha)=\alpha$。若 $P(|X|<x)=\alpha$，则 $x=$
(A) $Z_{\alpha/2}$；(B) $Z_{1-\alpha/2}$；
(C) $Z_{(1-\alpha)/2}$；(D) $Z_{1-\alpha}$。

独立计算与答案：**（C）$Z_{(1-\alpha)/2}$**。

由于标准正态分布关于 $0$ 对称且没有原子，
$$P(|X|<x)=P(-x<X<x)=\alpha
  \implies P(X\ge x)=P(X\le -x)=\frac{1-\alpha}{2}.$$
（连续性使 $\ge$ 与 $>$ 概率相同。）由 $Z_\beta$ 的定义
$P(X>Z_\beta)=\beta$，取 $\beta=\frac{1-\alpha}{2}$ 得
$$x=Z_{(1-\alpha)/2}.$$
正确选项为 (C)。

形式化命题 `p1_4_stmt`：对任意 $\alpha\in(0,1)$ 和实数 $x,z$，若
$P(|X|<x)=\alpha$ 且 $P(X>z)=\frac{1-\alpha}{2}$，则 $x=z$。
-/

/-- 第 1-4 题：若 $P(|X|<x)=\alpha$ 且 $P(X>z)=\frac{1-\alpha}{2}$，
则 $x=z$（即 $x=Z_{(1-\alpha)/2}$，对应选项 (C)）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (α x z : ℝ), 0 < α → α < 1 →
    probAbsLt x = α →
    upperTail z = (1 - α) / 2 →
    x = z

end

end awesome_exams.ma212.final.y2019_spring.p1_4
