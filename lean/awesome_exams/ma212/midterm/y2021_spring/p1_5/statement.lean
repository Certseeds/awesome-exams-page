module

public import awesome_exams.ma212.midterm.y2021_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_5

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-5

原题面：设随机变量 $X$ 的分布函数为 $F(x)$，且 $F(a)=0.5$，则正确的是（ ）
(A) 存在 $x_0<a$ 使 $F(x_0)>0.5$；
(B) 存在 $x_0$ 使 $F(x_0)>1$；
(C) 对任意 $x>a$ 有 $F(x)=1$；
(D) 对任意 $x>a$ 有 $F(x)\ge0.5$。

独立核算与答案：分布函数 $F$ 单调不减，故 $a<x$ 时
$$F(x)\ge F(a)=\frac12,$$
即任意 $x>a$ 有 $F(x)\ge0.5$，正确选项为 (D)。
对 (A)，单调性给出 $x_0<a$ 时 $F(x_0)\le F(a)=0.5$，不可能 $>0.5$；
对 (B)，分布函数值恒不超过 $1$；
对 (C)，如均匀分布 $U(0,2)$ 的分布函数在 $a=1$、$x=3/2$ 时值为 $3/4<1$。
-/

/-- 选择题 1-5（选项 (D)）：分布函数 $F$ 满足 $F(a)=\frac12$ 时，
任意 $x>a$ 均有 $F(x)\ge\frac12$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (F : ℝ → ℝ), IsCDF15 F → ∀ a x : ℝ, F a = 1 / 2 → a < x → 1 / 2 ≤ F x

end

end awesome_exams.ma212.midterm.y2021_spring.p1_5
