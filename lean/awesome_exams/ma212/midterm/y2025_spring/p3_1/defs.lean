module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-1 的给定对象

原题面：盒中有 4 个红球（编号 1--4）、3 个白球（编号 1--3）和 2 个黑球
（编号 1--2）。无放回地依次取出 3 个球，求：
(1) 第三次才取到红球的概率；
(2) 已知第二次取到白球条件下，第一次取到黑球的概率；
(3) 三次中恰好取到 1 红、1 白、1 黑（顺序不限）的概率。

独立核算与答案：
(1) 前两次均为非红（白或黑，共 5 个），第三次为红：
$$\frac{5}{9}\cdot\frac{4}{8}\cdot\frac{4}{7}=\frac{10}{63}.$$
(2) 由条件概率定义与对称性 $P(\text{第二次白})=\frac39$，
$$P(\text{第一次黑}\mid\text{第二次白})
=\frac{\frac29\cdot\frac38}{\frac39}
=\frac{1/12}{1/3}=\frac14.$$
(3) 恰一红一白一黑：
$$\frac{4\cdot3\cdot2\cdot3!}{9\cdot8\cdot7}
=\frac{144}{504}=\frac27.$$

建模约定：将 9 个球编号为 `Fin 9`：`0..3` 为红球、`4..6` 为白球、`7..8`
为黑球。`drawMeasure31` 是函数空间 `Fin 3 → Fin 9` 上的均匀测度；
`injective31` 是三个球互异（即无放回有序抽取）的事件。由于条件于
`injective31` 后，所有 $9\cdot8\cdot7=504$ 个互异有序三元组等可能，
`drawProb31 A` 即该无放回模型下的事件概率。
-/

/-- 函数空间 `Fin 3 → Fin 9` 上的均匀测度（每格取值独立均匀）。 -/
noncomputable def drawMeasure31 : Measure (Fin 3 → Fin 9) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 3 → Fin 9))

/-- 红球编号：`0..3`。 -/
def isRed31 (i : Fin 9) : Prop :=
  i.val < 4

/-- 白球编号：`4..6`。 -/
def isWhite31 (i : Fin 9) : Prop :=
  4 ≤ i.val ∧ i.val < 7

/-- 黑球编号：`7..8`。 -/
def isBlack31 (i : Fin 9) : Prop :=
  7 ≤ i.val

/-- 三次抽取的球互不相同（无放回）。 -/
def injective31 : Set (Fin 3 → Fin 9) :=
  {f : Fin 3 → Fin 9 | Function.Injective f}

/-- 事件：第三次才是第一次取到红球。 -/
def firstRedAtThird31 : Set (Fin 3 → Fin 9) :=
  {f : Fin 3 → Fin 9 |
    ¬ isRed31 (f 0) ∧ ¬ isRed31 (f 1) ∧ isRed31 (f 2)}

/-- 事件：第一次取到黑球。 -/
def firstBlack31 : Set (Fin 3 → Fin 9) :=
  {f : Fin 3 → Fin 9 | isBlack31 (f 0)}

/-- 事件：第二次取到白球。 -/
def secondWhite31 : Set (Fin 3 → Fin 9) :=
  {f : Fin 3 → Fin 9 | isWhite31 (f 1)}

/-- 事件：三次抽取中恰好各有一个红、白、黑球。 -/
def exactlyOneEach31 : Set (Fin 3 → Fin 9) :=
  {f : Fin 3 → Fin 9 |
    ∃ r w b : Fin 3,
      r ≠ w ∧ r ≠ b ∧ w ≠ b ∧
        isRed31 (f r) ∧ isWhite31 (f w) ∧ isBlack31 (f b)}

/-- 在无放回有序抽取模型下的事件概率
$P(A)=\frac{P_{\rm 均匀}(A\cap\{互异\})}{P_{\rm 均匀}(\{互异\})}$。 -/
noncomputable def drawProb31 (A : Set (Fin 3 → Fin 9)) : ℝ :=
  drawMeasure31.real (A ∩ injective31) / drawMeasure31.real injective31

/-- 条件概率 $P(A\mid B)$（在无放回抽取模型下）。 -/
noncomputable def condProb31 (A B : Set (Fin 3 → Fin 9)) : ℝ :=
  drawProb31 (A ∩ B) / drawProb31 B

end

end awesome_exams.ma212.midterm.y2025_spring.p3_1
