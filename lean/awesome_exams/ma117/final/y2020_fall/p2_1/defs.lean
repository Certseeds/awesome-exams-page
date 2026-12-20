module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_1

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-1 题（填空题）的给定对象

原题面：函数 $f(x)=x^2$ 有切线 $y=kx-1$，则 $k=\underline{\quad\quad}$ 或
$\underline{\quad\quad}$。

答案：$k=2$ 或 $k=-2$。

推理：设切点为 $(a,a^2)$。抛物线 $y=x^2$ 在 $x=a$ 处的切线斜率为 $2a$，
切线方程为 $y-a^2=2a(x-a)$，即 $y=2ax-a^2$。与直线 $y=kx-1$ 比较得
$k=2a$ 且 $-a^2=-1$，即 $a=\pm1$，从而 $k=\pm2$。
-/

/-- 直线 $y=kx-1$ 与抛物线 $y=x^2$ 相切（切于某点 $(a,a^2)$）。 -/
noncomputable def HasTangentLine2_1 (k : ℝ) : Prop :=
  ∃ a : ℝ, k = deriv (fun x : ℝ => x ^ 2) a ∧ k * a - 1 = a ^ 2

end

end awesome_exams.ma117.final.y2020_fall.p2_1
