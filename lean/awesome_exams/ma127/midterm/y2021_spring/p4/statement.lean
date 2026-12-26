module

public import awesome_exams.ma127.midterm.y2021_spring.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p4

@[expose] public section

/-!
# MA127 2021 春 期中 第四题

原题面：设 $\vec r(t)=f(t)\vec i+g(t)\vec j+h(t)\vec k$，其中
$$f(t)=\int_0^t\cos(x^2)\,dx,\quad
  g(t)=-t\cos t,\quad
  h(t)=\sum_{n=1}^{\infty}\frac{t^n}{n},$$
计算 $\vec r'(0)$。

答案：$\vec r'(0)=(1,-1,1)$。由
$f'(t)=\cos(t^2)$、$g'(t)=-\cos t+t\sin t$ 及
$h'(t)=\sum_{n\ge1}t^{n-1}=1/(1-t)$（$|t|<1$）得
$f'(0)=1$、$g'(0)=-1$、$h'(0)=1$，故
$\vec r'(0)=\vec i-\vec j+\vec k$。

形式化约定：
- `f4`,`g4`,`h4`,`r4` 见 `defs.lean`；
- 4-1 断言三个分量在 $t=0$ 处的导数分别为 $1,-1,1$
  （`HasDerivAt f4 1 0` 等）；
- 4-2 断言向量函数在 $t=0$ 处的导数
  `deriv r4 0 = ![1, -1, 1]`；
- 向量类型为 `Fin 3 → ℝ`，此处不涉及欧氏长度范数。
-/

/-- 第 4-1 题：各分量在 $t=0$ 处的导数为
$f'(0)=1$、$g'(0)=-1$、$h'(0)=1$。 -/
abbrev p4_1_stmt : Prop :=
  HasDerivAt f4 1 0 ∧ HasDerivAt g4 (-1) 0 ∧ HasDerivAt h4 1 0

/-- 第 4-2 题：$\vec r'(0)=(1,-1,1)$。 -/
abbrev p4_2_stmt : Prop :=
  deriv r4 0 = ![1, -1, 1]

end

end awesome_exams.ma127.midterm.y2021_spring.p4
