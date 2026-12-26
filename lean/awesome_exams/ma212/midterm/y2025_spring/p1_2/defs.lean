module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-2 的给定对象

原题面：随机事件 $A$ 和 $B$ 满足 $P(A)=P(B)=\frac12$ 且 $P(A\cup B)=1$，
判断以下哪一项正确：
(A) $A\cup B=\Omega$；
(B) $P(A-B)=0$；
(C) $P(A\cup \bar B)=1$；
(D) $A\cap B=\emptyset$。

独立核算：由概率测度的容斥公式，
$$P(A\cap B)=P(A)+P(B)-P(A\cup B)=\frac12+\frac12-1=0.$$
进一步，
$P(A\setminus B)=P(A)-P(A\cap B)=\frac12\ne0$，故 (B) 错；
$P(A\cap B^c)=P(A)-P(A\cap B)=\frac12$，于是
$P(A\cup B^c)=P(A)+P(B^c)-P(A\cap B^c)=\frac12\ne1$，故 (C) 错；
$P(A\cup B)=1$ 只给出 $A\cup B$ 与 $\Omega$ 相差一个零测集，不能推出
$A\cup B=\Omega$，故 (A) 的字面集合断言也不能由题设推出。
正确选项为 (D) 的概率版本 $P(A\cap B)=0$。

字面集合选项与概率结论的区别：选项 (D) 写作 $A\cap B=\emptyset$，这是
集合等式，强于概率等式 $P(A\cap B)=0$；抽象概率空间中零概率事件未必为空集。
答案文件说“因此两事件互斥（集合意义上可视为空交）”，严格地在一般概率空间中
只能得到 $P(A\cap B)=0$；若样本空间有限且每个样本点概率为正（例如有限等可能
样本空间），才可由 $P(A\cap B)=0$ 推出 $A\cap B=\emptyset$。
本形式化采用可由概率公理推出的结论 $P(A\cap B)=0$。
-/

/-- 交事件概率 $P(A\cap B)$。 -/
noncomputable def interProb12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B)

end

end awesome_exams.ma212.midterm.y2025_spring.p1_2
