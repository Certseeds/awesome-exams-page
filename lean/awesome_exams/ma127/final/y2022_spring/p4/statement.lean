module

public import awesome_exams.ma127.final.y2022_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p4

open scoped Topology

@[expose] public section

/-!
# MA127 2022 春 期末 第四题

题面：利用 Taylor 级数求
$\displaystyle\lim_{n\to\infty}\left(n^3\sin\frac2n-2n^2\right)$。

由 $\sin t=t-\frac{t^3}{3!}+O(t^5)$ 得
$n^3\sin\frac2n-2n^2=-\frac{8}{3!}+O(n^{-2})\to-\frac43$。
-/

/-- 第四题：该数列极限为 $-4/3$。 -/
abbrev p4_stmt : Prop :=
  Filter.Tendsto seq4 Filter.atTop (𝓝 (-4 / 3 : ℝ))

end

end awesome_exams.ma127.final.y2022_spring.p4
