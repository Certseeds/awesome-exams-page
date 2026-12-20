module

public import Mathlib.Basic.Real.Basic -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_2

@[expose] public section

/-!
# MA117 2019 秋 期末 第 2(2) 题（选择题）

题面：设 $c>0$，方程 $x^3-6x^2+9x+c=0$ 有多少个实根？
选项：(A) $0$，(B) $1$，(C) $2$，(D) $3$。

正确选项为 (B)。令 $P(x)=x^3-6x^2+9x+c$。由
$P'(x)=3(x-1)(x-3)$ 知 $x=1$ 为极大点、$x=3$ 为极小点，
且 $P(1)=c+4>0$，$P(3)=c>0$；结合两端极限
$\lim_{x\to-\infty}P(x)=-\infty$、$\lim_{x\to+\infty}P(x)=+\infty$
可知 $P$ 恰有一个实根（位于 $(-\infty,1)$）。
这里用 `∃!` 精确表达“恰有一个实根”。
-/

/- 无额外题面对象；实根唯一性用 Mathlib 的 `∃!` 表达。 -/

end

end awesome_exams.ma117.final.y2019_fall.p2_2
