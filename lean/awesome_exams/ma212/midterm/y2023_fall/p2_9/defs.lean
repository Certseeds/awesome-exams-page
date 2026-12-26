module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-9 的给定对象

原题面：两个相互独立的随机变量 $X,Y$ 均取值于 $\{0,1\}$，且
$P(X=0,Y=1)=\frac14$、$P(X=1,Y=0)=\frac16$，则
$P(X=0,Y=0)=\underline{\quad\quad\quad}$。

独立核算与答案（含回忆版疑点）：令
$p=P(X=0)$、$q=P(Y=1)$。由独立性，
$pq=P(X=0,Y=1)=\frac14$，
$(1-p)(1-q)=P(X=1,Y=0)=\frac16$。
于是 $p+q=1+\frac14-\frac16=\frac{13}{12}$，
且 $p,q$ 是方程 $t^2-\frac{13}{12}t+\frac14=0$ 的两根，
即 $\{p,q\}=\{3/4,1/3\}$。因此
$$P(X=0,Y=0)=p(1-q)\in\left\{\frac34\cdot\frac23,\
\frac13\cdot\frac14\right\}=\left\{\frac12,\frac1{12}\right\}.$$
两值均可由独立乘积分布实现（见下），故回忆版题目在现有条件下**有双解**；
若原卷意图唯一答案，应补充诸如 $P(X=0)\ge P(Y=1)$ 等条件。
这里按真值给出析取结论，并显式给出实现两值的乘积模型。

建模说明：`binaryIndep29` 记录二元事件 $A=\{X=0\}$、$B=\{Y=0\}$
的完全独立性（含四个格子的可乘性）；`independentModel29 p0 q0` 是
$X,Y$ 独立、$P(X=0)=p0$、$P(Y=0)=q0$ 的乘积测度，用于验证可达性。
-/

/-- 二元事件 $A,B$（在样本空间上）的完全独立性（四个区域均可乘）。 -/
noncomputable def binaryIndep29 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : Prop :=
  P.real (A ∩ B) = P.real A * P.real B ∧
  P.real (A ∩ Bᶜ) = P.real A * P.real Bᶜ ∧
  P.real (Aᶜ ∩ B) = P.real Aᶜ * P.real B ∧
  P.real (Aᶜ ∩ Bᶜ) = P.real Aᶜ * P.real Bᶜ

/-- 取值于 `Fin 2` 的单个二点分布，$P(0)=p_0$、$P(1)=1-p_0$。 -/
noncomputable def oneD29 (p0 : ℝ) : Measure (Fin 2) :=
  ∑ i : Fin 2, ENNReal.ofReal (if i = 0 then p0 else 1 - p0) •
    Measure.dirac i

/-- $X,Y$ 独立、$P(X=0)=p_0$、$P(Y=0)=q_0$ 的乘积测度。 -/
noncomputable def independentModel29 (p0 q0 : ℝ) : Measure (Fin 2 × Fin 2) :=
  (oneD29 p0).prod (oneD29 q0)

/-- 联合取值事件 $\{X=i,\ Y=j\}$。 -/
def cell29 (i j : Fin 2) : Set (Fin 2 × Fin 2) :=
  {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = j}

end

end awesome_exams.ma212.midterm.y2023_fall.p2_9
