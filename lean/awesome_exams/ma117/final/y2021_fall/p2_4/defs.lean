module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_4

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-4 题（填空题）的给定对象

原题面：若 $\lim\limits_{x\to\infty}\left(\dfrac{x+a}{x-a}\right)^x=8$，
则 $a=\underline{\quad\quad\quad}$。

答案：$a=\dfrac32\ln 2$。

推理：当 $x\to+\infty$ 时
$$\left(\frac{x+a}{x-a}\right)^x
=\left(1+\frac{2a}{x-a}\right)^x
\longrightarrow e^{2a}.$$
更具体地，
$x\ln\frac{x+a}{x-a}\to 2a$，因为
$\ln\frac{x+a}{x-a}\sim\frac{2a}{x-a}\sim\frac{2a}{x}$。
于是 $e^{2a}=8=2^3$，故 $2a=\ln8=3\ln2$，$a=\frac32\ln2$。

说明：题面用实数幂 $(x+a)/(x-a)$ 的 $x$ 次方，形式化为 `Real.rpow`。
当 $x\to+\infty$ 时分母 $x-a$ 最终为正且底数最终为正，极限不受有限个点影响。
-/

/-- 第 2-4 题的表达式 $\left(\dfrac{x+a}{x-a}\right)^x$（实指数幂）。 -/
noncomputable def expr2_4 (a x : ℝ) : ℝ :=
  Real.rpow ((x + a) / (x - a)) x

end

end awesome_exams.ma117.final.y2021_fall.p2_4
