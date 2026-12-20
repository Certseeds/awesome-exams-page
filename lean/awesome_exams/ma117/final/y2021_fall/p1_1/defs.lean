module

import Mathlib.Tactic.Linter.Header -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_1

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-1 题（选择题）的给定对象

原题面：设 $f(x)$ 在 $[-a,a]$（$a>0$）上连续，则
$$\int_{-a}^{a} f(x)\,dx=$$
(A) $\int_0^a (f(x)+f(-x))\,dx$；
(B) $\int_0^a (f(x)-f(-x))\,dx$；
(C) $0$；
(D) $2\int_0^a f(x)\,dx$。

答案：(A)。

推理：将积分拆成 $[-a,0]$ 与 $[0,a]$ 两段，并在第一段作代换 $u=-x$：
$$\int_{-a}^{0} f(x)\,dx=\int_{0}^{a} f(-u)\,du,$$
故 $\int_{-a}^{a} f(x)\,dx=\int_0^a\bigl(f(x)+f(-x)\bigr)\,dx$。
该恒等式对任意连续函数成立，不要求 $f$ 为奇函数或偶函数。
-/

end

end awesome_exams.ma117.final.y2021_fall.p1_1
