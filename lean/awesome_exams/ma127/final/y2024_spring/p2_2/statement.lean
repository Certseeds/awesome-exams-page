module

public import awesome_exams.ma127.final.y2024_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_2

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-2

题面：交换积分次序，
$\displaystyle\int_{-1}^{0}\int_{1-y}^{2} f(x,y)\,dx\,dy=
\underline{\quad\quad\quad}$。

独立核算：区域由不等式 $-1\le y\le0$、$1-y\le x\le2$ 给出。
由 $x\ge1-y$ 得 $y\ge1-x$，又 $x\le2$ 且 $y\le0$，
故等价描述为 $1\le x\le2$、$1-x\le y\le0$。
因此交换次序后的积分为
$$\int_{1}^{2}\int_{1-x}^{0} f(x,y)\,dy\,dx.$$
-/

/-- 2-2 题：对任意连续 $f$，交换积分次序给出
$\int_{1}^{2}\int_{1-x}^{0} f(x,y)\,dy\,dx$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ f : ℝ × ℝ → ℝ, Continuous f → original22 f = reversed22 f

end

end awesome_exams.ma127.final.y2024_spring.p2_2
