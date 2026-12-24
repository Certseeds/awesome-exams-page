module

public import awesome_exams.ma212.final.y2021_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-2

原题面：随机变量 $X$ 的可能值为 $x_1=-1$，$x_2=0$，$x_3=1$，且
$E(X)=0.1$，$D(X)=0.89$，则对应于 $x_1,x_2,x_3$ 的概率
$p_1,p_2,p_3$ 为（ ）。
(A) $p_1=0.4,p_2=0.1,p_3=0.5$；
(B) $p_1=0.1,p_2=0.1,p_3=0.5$；
(C) $p_1=0.5,p_2=0.1,p_3=0.4$；
(D) $p_1=0.4,p_2=0.5,p_3=0.5$。

独立核算与答案：设 $p=(p_1,p_2,p_3)$ 为概率质量函数。由
$-p_1+p_3=\frac{1}{10}$、$p_1+p_3=0.89+\frac{1}{100}=0.90$ 与
$p_1+p_2+p_3=1$ 解得
$p_1=\frac{2}{5}$，$p_2=\frac{1}{10}$，$p_3=\frac{1}{2}$，
正确选项为 (A)。
-/

/-- 1-2 题（选项 (A)）：若 $X$ 取值 $-1,0,1$ 的概率为 $p_0,p_1,p_2$，
满足 $E(X)=\frac{1}{10}$ 与 $D(X)=\frac{89}{100}$，则
$p_0=\frac25$，$p_1=\frac1{10}$，$p_2=\frac12$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ p : Fin 3 → ℝ,
    (∀ i : Fin 3, 0 ≤ p i) →
    (∑ i : Fin 3, p i = 1) →
    meanOf p = (1 : ℝ) / 10 →
    varOf p = (89 : ℝ) / 100 →
    p 0 = (2 : ℝ) / 5 ∧ p 1 = (1 : ℝ) / 10 ∧ p 2 = (1 : ℝ) / 2

end

end awesome_exams.ma212.final.y2021_fall.p1_2
