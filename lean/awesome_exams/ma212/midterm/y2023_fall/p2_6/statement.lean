module

public import awesome_exams.ma212.midterm.y2023_fall.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-6

原题面：设随机变量 $X$ 的分布函数为
$F(x)=\frac{a e^{b x}}{1+2e^x}$，则 $a=\underline{\quad\quad\quad}$，
$b=\underline{\quad\quad\quad}$。

独立核算与答案：分布函数在 $x\to+\infty$ 时趋于 $1$。
因分母 $\sim2e^x$，若 $b\ne1$ 则极限只能为 $0$ 或发散，
故 $b=1$；再由 $F(x)\to a/2$ 得 $a/2=1$，即 $a=2$。
-/

/-- 填空题 2-6：$F(x)=\frac{a e^{bx}}{1+2e^x}$ 为分布函数
当且仅当参数为 $a=2,\ b=1$（这里给出存在性与唯一性）。 -/
abbrev p2_6_stmt : Prop :=
  IsCDF26 (fun x : ℝ => F26 2 1 x) ∧
  ∀ a b : ℝ, IsCDF26 (fun x : ℝ => F26 a b x) → a = 2 ∧ b = 1

end

end awesome_exams.ma212.midterm.y2023_fall.p2_6
