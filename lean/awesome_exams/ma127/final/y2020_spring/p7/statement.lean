module

public import awesome_exams.ma127.final.y2020_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2020 春 期末 第 7 题

原题面：求满足
$$\lim_{x\to0}\frac{\cos(\sin x)-\sqrt{1-x^2}}{x^a}=b
\qquad (b\ne0)$$
的实数 $a,b$。

答案：$a=4,\ b=\frac13$。

计算：由泰勒展开与二项级数，
$$\cos(\sin x)=1-\frac{x^2}{2}+\frac{5}{24}x^4+O(x^6),$$
$$\sqrt{1-x^2}=1-\frac{x^2}{2}-\frac18x^4+O(x^6),$$
相减得
$$\cos(\sin x)-\sqrt{1-x^2}
=\left(\frac5{24}+\frac18\right)x^4+O(x^6)
=\frac13x^4+O(x^6),$$
故极限为 $\frac13 x^{4-a}$，当且仅当 $a=4,\ b=\frac13$ 时极限为
非零常数 $b$。

命题断言：对所有 $a,b\in\mathbb R$，当 $b\ne0$ 时，该极限等于 $b$
当且仅当 $a=4$ 且 $b=\frac13$。
-/

/-- 第 7 题：满足题设非零极限 $b$ 的实数恰为 $a=4,\ b=\frac13$。 -/
abbrev p7_stmt : Prop :=
  ∀ a b : ℝ, b ≠ 0 →
    (Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[≠] (0 : ℝ)) (𝓝 b) ↔
      a = 4 ∧ b = (1 : ℝ) / 3)

end

end awesome_exams.ma127.final.y2020_spring.p7
