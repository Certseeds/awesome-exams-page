module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_1

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-1 题（填空题）的给定对象

原题面：若 $f(x)=(x^2+1)(x^2+2)(x^2+3)(x^2+4)$，则
$f^{(6)}(0)=\underline{\quad\quad\quad}$。

答案：$7200$。

推理：令 $y=x^2$，则
$$(y+1)(y+2)(y+3)(y+4)
=y^4+10y^3+35y^2+50y+24.$$
在 $y$ 的三次项系数为 $10$，即 $f(x)$ 中 $x^6$ 的系数为 $10$：
$$f(x)=x^8+10x^6+35x^4+50x^2+24.$$
逐次求导六次后，$x^8$ 项成为 $\frac{8!}{2!}x^2=20160x^2$（在 $0$ 处为 $0$），
$x^6$ 项成为 $10\cdot 6!=7200$，其余项次数低于 $6$ 导数均为 $0$。
故 $f^{(6)}(0)=7200$。
-/

/-- 第 2-1 题的函数 $f(x)=(x^2+1)(x^2+2)(x^2+3)(x^2+4)$。 -/
noncomputable def f2_1 (x : ℝ) : ℝ :=
  (x ^ 2 + 1) * (x ^ 2 + 2) * (x ^ 2 + 3) * (x ^ 2 + 4)

end

end awesome_exams.ma117.final.y2021_fall.p2_1
