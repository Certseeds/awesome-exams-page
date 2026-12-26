module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-4 的给定对象

原题面：二维随机变量 $(X,Y)$ 的联合分布律为
$$P(X=0,Y=0)=0.06,\ P(X=0,Y=1)=0.15,\ P(X=0,Y=2)=\alpha,$$
$$P(X=1,Y=0)=\beta,\ P(X=1,Y=1)=0.35,\ P(X=1,Y=2)=0.21.$$
(1) 常数 $\alpha,\beta$ 需满足什么条件？
(2) 若 $X,Y$ 独立，求 $\alpha,\beta$；
(3) 若 $X,Y$ 独立，求 $X$ 与 $Y$ 的边缘分布律。

独立核算与答案：
(1) 所有频率非负且总和为 $1$，故
$\alpha\ge0,\ \beta\ge0$，且
$$0.06+0.15+0.35+0.21+\alpha+\beta=1
\iff \alpha+\beta=0.23=\frac{23}{100}.$$
（由此也自动有 $\alpha,\beta\le0.23$。）
(2) 在 (1) 下，记 $r=P(X=0)=0.21+\alpha$、$c=P(Y=2)=0.21+\alpha$。
独立性要求格 $(0,2)$ 满足
$$\alpha=(0.21+\alpha)^2.$$
令 $t=\alpha+0.21$，得 $t^2-t+0.21=0$，即 $(t-0.7)(t-0.3)=0$，
故 $\alpha=0.49$ 或 $0.09$。由 $\beta=0.23-\alpha\ge0$ 排除
$\alpha=0.49$，于是
$$\alpha=0.09=\frac9{100},\qquad \beta=0.14=\frac7{50}.$$
此时表格为
$0.06,0.15,0.09$ 与 $0.14,0.35,0.21$，
易验各格均满足可乘性。
(3) 上述独立情形下边缘分布为
$$P(X=0)=0.30,\ P(X=1)=0.70;$$
$$P(Y=0)=0.20,\ P(Y=1)=0.50,\ P(Y=2)=0.30.$$

建模说明：状态空间取 `Fin 2 × Fin 3`（第一坐标 $X\in\{0,1\}$，
第二坐标 $Y\in\{0,1,2\}$）；`weight34 α β p` 给出联合分布律，
`joint34 α β` 为其对应的有限测度；`indep34 α β` 表示联合测度为概率测度
且所有格子的概率等于两个边缘概率之积。
-/

/-- 联合分布表中状态 `p : Fin 2 × Fin 3` 的概率权重。 -/
noncomputable def weight34 (α β : ℝ) (p : Fin 2 × Fin 3) : ℝ :=
  if p.1 = 0 then
    if p.2 = 0 then 3 / 50
    else if p.2 = 1 then 3 / 20
    else α
  else
    if p.2 = 0 then β
    else if p.2 = 1 then 7 / 20
    else 21 / 100

/-- 由联合分布律得到的有限测度。 -/
noncomputable def joint34 (α β : ℝ) : Measure (Fin 2 × Fin 3) :=
  ∑ p : Fin 2 × Fin 3, ENNReal.ofReal (weight34 α β p) • Measure.dirac p

/-- $X,Y$ 独立：联合为概率测度且每一格概率等于两边缘概率之积。 -/
noncomputable def indep34 (α β : ℝ) : Prop :=
  IsProbabilityMeasure (joint34 α β) ∧
  ∀ i : Fin 2, ∀ j : Fin 3,
    (joint34 α β).real
        {p : Fin 2 × Fin 3 | p.1 = i ∧ p.2 = j} =
      (joint34 α β).real {p : Fin 2 × Fin 3 | p.1 = i} *
        (joint34 α β).real {p : Fin 2 × Fin 3 | p.2 = j}

end

end awesome_exams.ma212.midterm.y2023_fall.p3_4
