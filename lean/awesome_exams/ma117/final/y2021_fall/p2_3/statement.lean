module

public import awesome_exams.ma117.final.y2021_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_3

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-3 题（填空题）

原题面：用 Simpson 法则（$n=4$）估计
$\int_2^4\frac{1}{x-1}\,dx$，近似值为 $\underline{\quad\quad\quad}$。

答案：$\dfrac{11}{10}$。

命题 `p2_3_stmt` 断言 `simpson2_3 = 11/10`。`simpson2_3` 在 `defs.lean` 中
按 $n=4$、步长 $h=1/2$ 的 Simpson 和明确展开：
节点 $x_i=2+i/2$，函数值 $f_i=1/(x_i-1)$，
$$\frac{1/2}{3}\left(f_0+4f_1+2f_2+4f_3+f_4\right)
=\frac16\left(1+\frac83+1+\frac85+\frac13\right)=\frac{11}{10}.$$
-/

/-- 第 2-3 题：$n=4$ Simpson 法估计值为 $11/10$。 -/
abbrev p2_3_stmt : Prop :=
  simpson2_3 = (11 / 10 : ℝ)

end

end awesome_exams.ma117.final.y2021_fall.p2_3
