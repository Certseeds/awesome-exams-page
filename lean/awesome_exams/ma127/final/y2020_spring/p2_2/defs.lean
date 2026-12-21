module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_2

@[expose] public section

/-!
# MA127 2020 春 期末 2-2 的给定对象

原题面：下列哪一个函数在补充定义 $f(0,0)=0$ 后在 $(0,0)$ 处两个偏导数都存在？
(A) $\dfrac{xy}{x^2+y^2}$
(B) $\dfrac{x^2-y^2}{x^2+y^2}$
(C) $\sqrt{x^2+y^2}\sin\dfrac1{x^2+y^2}$
(D) $\dfrac{x^4+y^2}{x^2+y^2}$

以下将四个候选函数在原点补充定义为 $0$。
-/

/-- 候选 (A)：$f(x,y)=\dfrac{xy}{x^2+y^2}$（$x^2+y^2>0$），$f(0,0)=0$。 -/
noncomputable def optionA2_2 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else x * y / (x ^ 2 + y ^ 2)

/-- 候选 (B)：$f(x,y)=\dfrac{x^2-y^2}{x^2+y^2}$（除原点），$f(0,0)=0$。 -/
noncomputable def optionB2_2 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)

/-- 候选 (C)：$f(x,y)=\sqrt{x^2+y^2}\sin\dfrac1{x^2+y^2}$（除原点），$f(0,0)=0$。 -/
noncomputable def optionC2_2 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0
  else Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (1 / (x ^ 2 + y ^ 2))

/-- 候选 (D)：$f(x,y)=\dfrac{x^4+y^2}{x^2+y^2}$（除原点），$f(0,0)=0$。 -/
noncomputable def optionD2_2 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else (x ^ 4 + y ^ 2) / (x ^ 2 + y ^ 2)

/-- 函数 $f$ 在 $(0,0)$ 处两个偏导数都存在：
即一元函数 $x\mapsto f(x,0)$ 与 $y\mapsto f(0,y)$ 在 $0$ 处均可导。 -/
def HasBothPartialDerivsAtOrigin2_2 (f : ℝ → ℝ → ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => f x 0) 0 ∧
    DifferentiableAt ℝ (fun y : ℝ => f 0 y) 0

end

end awesome_exams.ma127.final.y2020_spring.p2_2
