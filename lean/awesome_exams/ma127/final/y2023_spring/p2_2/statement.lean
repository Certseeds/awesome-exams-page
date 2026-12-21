module

public import awesome_exams.ma127.final.y2023_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_2

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-2

题面：若函数 $f(x)$ 的麦克劳林级数为
$\sum_{n=1}^{\infty}\frac{x^{2n+2}}{n(n+4)2^{n}}$，
则 $f^{(6)}(0)=\underline{\quad\quad\quad}$。

独立计算：$x^6$ 项对应原下标 $n=2$（因 $2n+2=6$），系数为
$$\frac{1}{2(2+4)2^2}=\frac1{48}.$$
故 $\frac{f^{(6)}(0)}{6!}=\frac1{48}$，即
$f^{(6)}(0)=6!/48=720/48=15$。
-/

/-- 2-2 题：$f^{(6)}(0)=15$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ f : ℝ → ℝ, HasMaclaurinSeries22 f → iteratedDeriv 6 f 0 = 15

end

end awesome_exams.ma127.final.y2023_spring.p2_2
