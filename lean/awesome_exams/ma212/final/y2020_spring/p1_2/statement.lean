module

public import awesome_exams.ma212.final.y2020_spring.p1_2.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_2

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 选择题 1-2

原题面：随机变量 $X$ 的概率密度为
$f(x)=\begin{cases}c e^{-2x},&x\ge 0,\\0,&x<0,\end{cases}$
则 $E(X)=(\ )$。
- (A) $\frac12$；
- (B) $1$；
- (C) $2$；
- (D) $\frac14$。

独立核算：
密度归一化给出
$\int_0^\infty c e^{-2x}\,dx=\frac c2=1$，故 $c=2$。
于是
$E(X)=\int_0^\infty x\cdot 2e^{-2x}\,dx=2\cdot\frac{1!}{2^2}=\frac12$。
（对一般 $c>0$，有 $\int_0^\infty x\,c e^{-2x}\,dx=c/4$；当 $c=2$ 时得 $1/2$。）

答案：(A) $\frac12$。
-/

/-- 第 1-2 题：归一化确定 $c=2$，且此时 $E(X)=1/2$；一般地
`measure12 c` 是概率测度当且仅当 $c=2$，且其均值为 $c/4$。 -/
abbrev p1_2_stmt : Prop :=
  (IsProbabilityMeasure (measure12 2)) ∧
    (∫ x : ℝ, x ∂(measure12 2)) = 1 / 2 ∧
    (∀ c : ℝ, 0 < c → (IsProbabilityMeasure (measure12 c) ↔ c = 2)) ∧
    (∀ c : ℝ, 0 < c → (∫ x : ℝ, x ∂(measure12 c)) = c / 4)

end

end awesome_exams.ma212.final.y2020_spring.p1_2
