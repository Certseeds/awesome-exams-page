module

public import awesome_exams.ma212.final.y2022_spring.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_2

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-2 题

题面：设离散型随机变量 $X$ 的期望为 $\frac{11}{18}$，且其频率函数如下，
其中 $a$ 和 $b$ 为常数：

| $x$ | $a$ | $1$ | $b$ |
| :---: | :---: | :---: | :---: |
| $p$ | $b$ | $\frac12$ | $a$ |

(1) 求 $a^2+b^2$ 的值；
(2) 求 $Z=\frac12 X-\frac14$ 的方差 $D(Z)$。

独立核算：
由概率归一化，$a+\frac12+b=1$，即 $a+b=\frac12$。
又 $E(X)=a\cdot b+1\cdot\frac12+b\cdot a=2ab+\frac12=\frac{11}{18}$，
所以 $2ab=\frac{11}{18}-\frac12=\frac19$，即 $ab=\frac1{18}$。
于是
$$
a^2+b^2=(a+b)^2-2ab=\frac14-\frac19=\frac5{36}.
$$
（进而 $a,b$ 为 $t^2-\frac12t+\frac1{18}=0$ 的两根，即 $\{a,b\}=\{\frac13,\frac16\}$。）
再求二阶矩：
$$
E(X^2)=a^2\cdot b+1^2\cdot\frac12+b^2\cdot a
=ab(a+b)+\frac12
=\frac1{18}\cdot\frac12+\frac12
=\frac{19}{36}.
$$
于是
$$
D(X)=E(X^2)-E(X)^2
=\frac{19}{36}-\left(\frac{11}{18}\right)^2
=\frac{171}{324}-\frac{121}{324}
=\frac{50}{324}=\frac{25}{162}.
$$
由方差性质（常数不影响方差、乘常数 $c$ 方差乘 $c^2$），
$Z=\frac12 X-\frac14$ 满足
$$
D(Z)=\left(\frac12\right)^2D(X)=\frac14\cdot\frac{25}{162}=\frac{25}{648}.
$$

答案：(1) $\dfrac{5}{36}$；(2) $\dfrac{25}{648}$。
-/

/-- 3-2(1)：由题设频率函数与 $E(X)=11/18$，得 $a^2+b^2=5/36$。 -/
abbrev p3_2_1_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a + b + 1 / 2 = 1 →
    mean32 a b = 11 / 18 →
    a ^ 2 + b ^ 2 = 5 / 36

/-- 3-2(2)：在上述分布下 $Z=\frac12X-\frac14$ 的方差为 $25/648$。 -/
abbrev p3_2_2_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a + b + 1 / 2 = 1 →
    mean32 a b = 11 / 18 →
    varZ32 a b = 25 / 648

/-- 第 3-2 题：两个小问的合取。 -/
abbrev p3_2_stmt : Prop :=
  p3_2_1_stmt ∧ p3_2_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_2
