module

public import awesome_exams.ma212.midterm.y2022_fall.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-3

原题面：3 扇窗只有 1 扇开着；无记忆的鸟每次随机飞窗，
$X$ 为飞出所需尝试次数。有记忆的聪明鸟不重复尝试同一扇窗，
$Y$ 为其飞出所需尝试次数。
(1) 求 $X$ 的分布律；(2) 求 $Y$ 的分布律；
(3) 求 $P(X<Y)$。

独立核算与答案：
(1) $P(X=k)=\frac13(\frac23)^{k-1}$（$k\ge1$）；
(2) $P(Y=k)=\frac13$（$k=1,2,3$）；
(3) 按独立假设
$P(X<Y)=0+\frac13\cdot\frac13+\frac13\cdot\frac59=\frac8{27}$。
（题面未声明独立；若不独立则不能由边缘分布唯一确定。）
-/

/-- 解答题 3-3(1)：$X$ 的单点概率
$P(X=k+1)=\frac13(\frac23)^k$，且总概率为 $1$。 -/
abbrev p3_3_1_stmt : Prop :=
  IsProbabilityMeasure geomMeasure33 ∧
  (∀ k : ℕ, geomMeasure33.real {k + 1} =
    (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k)

/-- 解答题 3-3(2)：$Y$ 在 $\{1,2,3\}$ 上均匀。 -/
abbrev p3_3_2_stmt : Prop :=
  IsProbabilityMeasure yMeasure33 ∧
  (∀ k : Fin 3, yMeasure33.real {k} = 1 / 3)

/-- 解答题 3-3(3)：独立假设下 $P(X<Y)=8/27$。 -/
abbrev p3_3_3_stmt : Prop :=
  IsProbabilityMeasure pairMeasure33 ∧
  pairMeasure33.real {p : ℕ × Fin 3 | p.1 < yVal33 p.2} = 8 / 27

/-- 解答题 3-3 三个小问的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.midterm.y2022_fall.p3_3
