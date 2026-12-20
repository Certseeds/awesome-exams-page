module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p5

@[expose] public section

/-!
# MA117 2022 秋 期末 第 5 题（计算题）的给定对象

原题面：设 $f$ 在 $x=1$ 处可导，且 $f(1)=1,\ f'(1)=2$，求
$$\lim_{n\to\infty}\left(f\left(1+\frac1n\right)\right)^n$$

计算：由可导与 $f(1)=1$，
$f(1+h)=1+2h+o(h)$（$h\to0$）。取 $h=1/n$，则
$$n\ln f\left(1+\frac1n\right)
  =n\ln\left(1+\frac2n+o\left(\frac1n\right)\right)\to2,$$
故原极限为 $e^2$。

给定对象 `seq5 f` 编码待求极限的数列 $n\mapsto\bigl(f(1+1/n)\bigr)^n$。
-/

/-- 第 5 题待求极限的数列 $n\mapsto\bigl(f(1+\frac1n)\bigr)^n$。 -/
noncomputable def seq5 (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (f (1 + 1 / (n : ℝ))) ^ n

end

end awesome_exams.ma117.final.y2022_fall.p5
