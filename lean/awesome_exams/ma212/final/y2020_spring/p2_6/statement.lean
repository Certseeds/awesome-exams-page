module

public import awesome_exams.ma212.final.y2020_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_6

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-!
# MA212 2020 春 期末 填空题 2-6

原题面：$X\sim b(n,p)$，且 $E(X)=2$、$D(X)=1$，
则 $P\{X>1\}=$ $\underline{\quad\quad\quad}$。

独立核算：
二项分布 $b(n,p)$ 有 $E(X)=np$、$D(X)=np(1-p)$。由题设
$np=2$、$np(1-p)=1$，两式相除得 $1-p=\frac12$，故 $p=\frac12$、$n=4$。
于是
$$
P\{X>1\}=1-P\{X=0\}-P\{X=1\}
=1-\left(\frac12\right)^4-4\left(\frac12\right)^4
=1-\frac{5}{16}=\frac{11}{16}.
$$

答案：$\dfrac{11}{16}$。
-/

/-- 第 2-6 题：二项分布参数满足 $E(X)=2$、$D(X)=1$ 时必有
$n=4$、$p=1/2$，且 $P\{X>1\}=11/16$。 -/
abbrev p2_6_stmt : Prop :=
  ∀ (n : ℕ) (p : I),
    mean26 n p = 2 →
    variance26 n p = 1 →
    n = 4 ∧ (p : ℝ) = 1 / 2 ∧
      (binomial n p).real {k : ℕ | 1 < k} = 11 / 16

end

end awesome_exams.ma212.final.y2020_spring.p2_6
