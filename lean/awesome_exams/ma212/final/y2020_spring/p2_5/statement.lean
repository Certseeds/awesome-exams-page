module

public import awesome_exams.ma212.final.y2020_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_5

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 填空题 2-5

原题面：随机变量 $X,Y$ 相互独立且都服从泊松分布 $P(3)$，
则 $\operatorname{Cov}(2X-Y,X+Y)=$ $\underline{\quad\quad\quad}$。

独立核算：
泊松分布 $P(\lambda)$ 的均值和方差均为 $\lambda$，故 $E(X)=D(X)=3$、
$E(Y)=D(Y)=3$。由独立性，$\operatorname{Cov}(X,Y)=0$。由协方差的
双线性性：
$$
\operatorname{Cov}(2X-Y,X+Y)
=2\operatorname{Cov}(X,X)+2\operatorname{Cov}(X,Y)
-\operatorname{Cov}(Y,X)-\operatorname{Cov}(Y,Y)
=2D(X)+0-0-D(Y)
=2\cdot3-3=3.
$$

答案：$3$。
-/

/-- 第 2-5 题：在独立泊松 $P(3)$ 假设下，
$\operatorname{Cov}(2X-Y,X+Y)=3$。 -/
abbrev p2_5_stmt : Prop :=
  covariance (fun p : ℕ × ℕ => 2 * X25 p - Y25 p)
    (fun p : ℕ × ℕ => X25 p + Y25 p) poissonPair25 = 3

end

end awesome_exams.ma212.final.y2020_spring.p2_5
