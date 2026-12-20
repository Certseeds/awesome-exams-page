module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_3

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-3 题（填空题）的给定对象

原题面：用 Simpson 法则（$n=4$）估计
$\int_2^4\frac{1}{x-1}\,dx$，近似值为 $\underline{\quad\quad\quad}$。

答案：$\dfrac{11}{10}$。

推理：区间 $[2,4]$ 四等分，步长 $h=\frac{4-2}{4}=\frac12$，
节点 $x_i=2+\frac{i}{2}$（$i=0,1,2,3,4$），即
$2,\frac52,3,\frac72,4$，对应函数值
$$f_i=\frac{1}{x_i-1}=1,\ \frac23,\ \frac12,\ \frac25,\ \frac13.$$
$n=4$ 的 Simpson 和公式为
$$\frac{h}{3}\bigl(f_0+4f_1+2f_2+4f_3+f_4\bigr)
=\frac16\left(1+4\cdot\frac23+2\cdot\frac12+4\cdot\frac25+\frac13\right).$$
括号内为 $1+\frac83+1+\frac85+\frac13=5+\frac85=\frac{33}{5}$，
故近似值为 $\frac16\cdot\frac{33}{5}=\frac{11}{10}=1.1$。
（精确值 $\int_2^4\frac{dx}{x-1}=\ln3\approx1.0986$。）
-/

/-- Simpson 法则节点 $x_i=2+i/2$，$i=0,\dots,4$。 -/
noncomputable def node2_3 (i : ℕ) : ℝ := 2 + (i : ℝ) / 2

/-- 被积函数 $f(x)=1/(x-1)$ 在节点 $x_i$ 处的值。 -/
noncomputable def value2_3 (i : ℕ) : ℝ := 1 / (node2_3 i - 1)

/-- 第 2-3 题的 $n=4$ Simpson 和
$\frac{h}{3}(f_0+4f_1+2f_2+4f_3+f_4)$，其中 $h=1/2$。 -/
noncomputable def simpson2_3 : ℝ :=
  (1 / 6 : ℝ) *
    (value2_3 0 + 4 * value2_3 1 + 2 * value2_3 2 +
      4 * value2_3 3 + value2_3 4)

end

end awesome_exams.ma117.final.y2021_fall.p2_3
