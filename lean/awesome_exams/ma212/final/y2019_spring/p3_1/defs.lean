module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-1 的给定对象

原题面：有朋友自远方来，他乘火车、轮船、汽车、飞机来的概率分别是
$0.3,0.2,0.1,0.4$。如果他乘火车、轮船、汽车，则迟到的概率分别是
$\frac14,\frac13,\frac1{12}$，而乘飞机不会迟到。可他迟到了，问他是
乘火车来的概率为多少？

建模约定（严格有限概率空间）：
- 状态空间为 `Fin 4 × Bool`：第一个分量表示交通方式，
  `0=火车, 1=轮船, 2=汽车, 3=飞机`；第二个分量 `Bool` 表示是否迟到
  （`true=迟到`）。
- `routeProb r` 给出乘各交通工具的先验概率
  $(0.3,0.2,0.1,0.4)=(3/10,1/5,1/10,2/5)$；
- `lateGiven r` 给出在交通工具 $r$ 条件下迟到的概率
  $(1/4,1/3,1/12,0)$；
- `jointProb r b = routeProb r * (if b then lateGiven r else 1 - lateGiven r)`
  是联合概率（对每个 $r$，迟到与不迟到条件概率之和为 $1$）；
- `μ3_1` 是状态空间上以 `jointProb` 为点质量的概率测度
  （对全部 $8$ 个状态求加权 Dirac 测度之和；总质量为 $1$）；
- `eventTrain`、`eventLate` 分别是“乘火车”与“迟到”事件；
- `condTrainGivenLate = μ3_1.real (eventTrain ∩ eventLate) / μ3_1.real eventLate`
  是条件概率 $P(\text{火车}\mid\text{迟到})$。
-/

/-- 乘各交通工具的先验概率：火车 $0.3$、轮船 $0.2$、汽车 $0.1$、飞机 $0.4$。 -/
noncomputable def routeProb : Fin 4 → ℝ :=
  ![3 / 10, 1 / 5, 1 / 10, 2 / 5]

/-- 在给定交通工具条件下迟到的概率：火车 $1/4$、轮船 $1/3$、汽车 $1/12$、飞机 $0$。 -/
noncomputable def lateGiven : Fin 4 → ℝ :=
  ![1 / 4, 1 / 3, 1 / 12, 0]

/-- 状态（交通方式, 是否迟到）的联合概率。 -/
noncomputable def jointProb (r : Fin 4) (b : Bool) : ℝ :=
  routeProb r * (if b then lateGiven r else 1 - lateGiven r)

/-- 状态空间 `Fin 4 × Bool` 上的联合概率测度。 -/
noncomputable def μ3_1 : Measure (Fin 4 × Bool) :=
  ∑ r : Fin 4, ∑ b : Bool,
    ENNReal.ofReal (jointProb r b) • Measure.dirac (r, b)

/-- 事件“乘火车来”（交通方式为 `0`）。 -/
def eventTrain : Set (Fin 4 × Bool) := {p | p.1 = 0}

/-- 事件“迟到”。 -/
def eventLate : Set (Fin 4 × Bool) := {p | p.2 = true}

/-- 条件概率 $P(\text{火车}\mid\text{迟到})$。 -/
noncomputable def condTrainGivenLate : ℝ :=
  μ3_1.real (eventTrain ∩ eventLate) / μ3_1.real eventLate

end

end awesome_exams.ma212.final.y2019_spring.p3_1
