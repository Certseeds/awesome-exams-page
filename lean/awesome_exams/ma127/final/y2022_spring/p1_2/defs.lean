module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_2

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-2 的给定对象

题面给出的二元函数
$$f(x,y)=\begin{cases}
y^2\sin\dfrac{1}{x^2+y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
`partialX f` 定义为对第一个变元切片求导所得的函数
$(x,y)\mapsto \partial_x f(x,y)$；在本题中所有切片均可导，
故它处处等于通常意义下的 $f_x(x,y)$。
-/

/-- 题中给出的二元函数 $f$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = ((0 : ℝ), (0 : ℝ)) then 0
  else p.2 ^ 2 * Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))

/-- 偏导数 $f_x(p)$ 存在（第一个变元的一元切片在对应点可导）。 -/
def partialDerivExistsX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$ 存在（第二个变元的一元切片在对应点可导）。 -/
def partialDerivExistsY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y : ℝ => f (p.1, y)) p.2

/-- 偏导函数 $f_x(x,y)=\partial_x f(x,y)$，由对第一变元切片求导给出。 -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun x : ℝ => f (x, p.2)) p.1

end

end awesome_exams.ma127.final.y2022_spring.p1_2
