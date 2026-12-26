module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_5

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-5

原题面：If $f(x)=\dfrac{x^{10}}{1+2x}$, then
$f^{(15)}(0)=\underline{\quad\quad\quad}$。

答案：$-32\cdot15!$。在 $x=0$ 附近 $|2x|<1$ 时
$$f(x)=x^{10}\sum_{k=0}^{\infty}(-2x)^k
     =\sum_{k=0}^{\infty}(-2)^k x^{k+10},$$
$x^{15}$ 的系数为 $(-2)^5=-32$，故
$f^{(15)}(0)=15!\cdot(-32)=-32\cdot15!$。

形式化约定：命题直接用 `iteratedDeriv` 断言 $f$ 在 $0$ 处的
第 $15$ 阶导数等于 $-32\cdot15!$。
-/

/-- 第 2-5 题：$f(x)=\dfrac{x^{10}}{1+2x}$ 的
$f^{(15)}(0)=-32\cdot15!$。 -/
abbrev p2_5_stmt : Prop :=
  iteratedDeriv 15 (fun x : ℝ => x ^ 10 / (1 + 2 * x)) 0 =
    -32 * (Nat.factorial 15 : ℝ)

end

end awesome_exams.ma127.midterm.y2024_spring.p2_5
