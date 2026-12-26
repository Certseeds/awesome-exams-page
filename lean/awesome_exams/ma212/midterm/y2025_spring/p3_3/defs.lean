module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-3 的给定对象

原题面：抽奖箱中有 10 张券：3 张一等奖、4 张二等奖、3 张谢谢参与。
玩家依次不放回地抽取 2 张券，$X$ 表示抽到一等奖的数量，$Y$ 表示抽到二等奖
数量。
(1) 求 $(X,Y)$ 的联合概率分布表并验证合法性；
(2) 求 $X,Y$ 的边际分布并判断独立性；
(3) 求 $Z=X+Y$ 的概率分布。

独立核算与答案：两次不放回抽取的券（作为无序对）共 $\binom{10}{2}=45$ 种，
各对等可能。按奖券类别计数：
- $(0,0)$：两券均无奖，$\binom32=3$，概率 $1/15$；
- $(2,0)$：两券均一等奖，$\binom32=3$，概率 $1/15$；
- $(0,2)$：两券均二等奖，$\binom42=6$，概率 $2/15$；
- $(1,0)$：一一等奖一无奖，$3\cdot3=9$，概率 $1/5$；
- $(0,1)$：一三等奖一无奖，$4\cdot3=12$，概率 $4/15$；
- $(1,1)$：一一等奖一三等奖，$3\cdot4=12$，概率 $4/15$。
其余组合概率为 $0$。上述权重和为 $1$，验证了合法性。

边际分布：
$X$ 取 $0,1,2$ 的概率分别为
$\frac{3+12+6}{45}=\frac7{15}$、
$\frac{9+12}{45}=\frac7{15}$、
$\frac3{45}=\frac1{15}$；
$Y$ 取 $0,1,2$ 的概率分别为
$\frac{3+9+3}{45}=\frac13$、
$\frac{12+12}{45}=\frac8{15}$、
$\frac6{45}=\frac2{15}$。
且 $P(X=1,Y=1)=\frac4{15}\ne\frac7{15}\cdot\frac8{15}$，故不独立。

$Z=X+Y$ 取 $0,1,2$ 的概率分别为
$\frac1{15}$、$\frac{9+12}{45}=\frac7{15}$、
$\frac{3+6+12}{45}=\frac7{15}$。

建模约定：状态空间 `Fin 3 × Fin 3` 的坐标 $(i,j)$ 对应取值 $(X,Y)=(i,j)$，
`weight33 i j` 为联合概率表中的权重，`measure33` 为加权 `dirac` 之和。
`probX33`、`probY33`、`probZ33` 分别为按该测度计算的边际与和分布概率。
-/

/-- 联合分布权重 $P(X=i,Y=j)$。 -/
noncomputable def weight33 (i j : Fin 3) : ℝ :=
  if i.val = 0 ∧ j.val = 0 then (1 : ℝ) / 15
  else if i.val = 2 ∧ j.val = 0 then (1 : ℝ) / 15
  else if i.val = 0 ∧ j.val = 2 then (2 : ℝ) / 15
  else if i.val = 1 ∧ j.val = 0 then (1 : ℝ) / 5
  else if i.val = 0 ∧ j.val = 1 then (4 : ℝ) / 15
  else if i.val = 1 ∧ j.val = 1 then (4 : ℝ) / 15
  else 0

/-- 按联合权重构造在 `Fin 3 × Fin 3` 上的离散概率测度。 -/
noncomputable def measure33 : Measure (Fin 3 × Fin 3) :=
  ∑ p : Fin 3 × Fin 3,
    ENNReal.ofReal (weight33 p.1 p.2) • Measure.dirac p

/-- 联合概率 $P(X=i,Y=j)$。 -/
noncomputable def probJoint33 (i j : Fin 3) : ℝ :=
  measure33.real {p : Fin 3 × Fin 3 | p.1 = i ∧ p.2 = j}

/-- $X$ 的边际概率 $P(X=i)$。 -/
noncomputable def probX33 (i : Fin 3) : ℝ :=
  measure33.real {p : Fin 3 × Fin 3 | p.1 = i}

/-- $Y$ 的边际概率 $P(Y=j)$。 -/
noncomputable def probY33 (j : Fin 3) : ℝ :=
  measure33.real {p : Fin 3 × Fin 3 | p.2 = j}

/-- $Z=X+Y$ 的概率 $P(Z=k)$（$k=0,1,2$）。 -/
noncomputable def probZ33 (k : Fin 3) : ℝ :=
  measure33.real {p : Fin 3 × Fin 3 | p.1.val + p.2.val = k.val}

end

end awesome_exams.ma212.midterm.y2025_spring.p3_3
