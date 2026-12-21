module

public import awesome_exams.ma127.final.y2024_spring.p1_4.defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_4

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-4

题面：设 $f(x)=x\sin x\cos x$，则 $f^{(100)}(0)=$

- (A) $\dfrac{2^{98}}{99!}$；
- (B) $-\dfrac{2^{98}}{99!}$；
- (C) $100\cdot2^{98}$；
- (D) $-100\cdot2^{98}$。

独立核算：$f(x)=\dfrac{x}{2}\sin(2x)$，而
$$\sin(2x)=\sum_{k=0}^{\infty}\frac{(-1)^k2^{2k+1}x^{2k+1}}{(2k+1)!},$$
故
$$f(x)=\sum_{k=0}^{\infty}\frac{(-1)^k2^{2k}x^{2k+2}}{(2k+1)!}.$$
$x^{100}$ 项对应 $k=49$，系数为
$\dfrac{(-1)^{49}2^{98}}{99!}=-\dfrac{2^{98}}{99!}$。
由麦克劳林系数 $f^{(100)}(0)/100!=-\dfrac{2^{98}}{99!}$ 得
$f^{(100)}(0)=-100\cdot2^{98}$。正确选项为 (D)。
-/

/-- 1-4 题：$f^{(100)}(0)=-100\cdot2^{98}$。 -/
abbrev p1_4_stmt : Prop :=
  iteratedDeriv 100 f14 0 = -100 * (2 : ℝ) ^ 98

end

end awesome_exams.ma127.final.y2024_spring.p1_4
