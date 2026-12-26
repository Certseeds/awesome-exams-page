module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_4

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-4

原题面：设 $f(x)=\dfrac{x-1}{4-x}$，那么
$f^{(10)}(0)=\underline{\quad\quad\quad}$。

答案：$\dfrac{3\cdot10!}{4^{11}}$（无答案文件，主代理演算核定）。
由
$$\frac{x-1}{4-x}=-1+\frac3{4-x}
 =-1+\sum_{n=0}^{\infty}\frac{3x^n}{4^{n+1}},$$
得 $f^{(n)}(x)=\dfrac{3\cdot n!}{(4-x)^{n+1}}$，
故 $f^{(10)}(0)=\dfrac{3\cdot10!}{4^{11}}$。

形式化约定：命题直接用 `iteratedDeriv 10` 断言 $f$ 在 $0$ 处的
第 $10$ 阶导数等于上述有理数。
-/

/-- 第 2-4 题：$f(x)=\dfrac{x-1}{4-x}$ 的
$f^{(10)}(0)=\dfrac{3\cdot10!}{4^{11}}$。 -/
abbrev p2_4_stmt : Prop :=
  iteratedDeriv 10 (fun x : ℝ => (x - 1) / (4 - x)) 0 =
    3 * (Nat.factorial 10 : ℝ) / (4 : ℝ) ^ 11

end

end awesome_exams.ma127.midterm.y2025_spring.p2_4
