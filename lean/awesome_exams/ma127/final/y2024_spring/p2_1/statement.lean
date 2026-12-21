module

public import awesome_exams.ma127.final.y2024_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-1

题面：$\lim\limits_{n\to\infty}
\sqrt[n]{2024\sin^2 n+\cos^2 n}=\underline{\quad\quad\quad}$。

独立核算：因为 $1 \le 1 + 2023\sin^2 n$ 的下界给出
$$1\le 2024\sin^2 n+\cos^2 n
 =1+2023\sin^2 n\le 2024,$$
故
$$1\le\sqrt[n]{2024\sin^2 n+\cos^2 n}\le 2024^{1/n}\to1,$$
由夹逼定理极限为 $1$。
-/

/-- 2-1 题：该数列的 $n$ 次根极限为 $1$。 -/
abbrev p2_1_stmt : Prop :=
  Tendsto seq21 atTop (𝓝 (1 : ℝ))

end

end awesome_exams.ma127.final.y2024_spring.p2_1
