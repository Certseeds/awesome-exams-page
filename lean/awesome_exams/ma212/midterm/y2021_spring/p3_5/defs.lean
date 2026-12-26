module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-5 的给定对象

原题面：设随机变量 $X,Y$ 的分布函数分别为
$$F_X(x)=\begin{cases}0,&x<0,\\\frac13,&0\le x<1,\\1,&x\ge1,\end{cases}
\quad
F_Y(y)=\begin{cases}0,&y<1,\\\frac12,&1\le y<2,\\1,&y\ge2,\end{cases}$$
且 $P(X=1,Y=1)=\frac13$。
(a) 求 $X,Y$ 的联合频率函数；(b) 判断 $X,Y$ 是否独立；
(c) 求 $P(X=k\mid Y=1)$。

独立核算与答案：由 $F_X$ 得 $P(X=0)=\frac13,\ P(X=1)=\frac23$；
由 $F_Y$ 得 $P(Y=1)=\frac12,\ P(Y=2)=\frac12$。再由
$P(X=1,Y=1)=\frac13$，
$$P(X=1,Y=2)=\frac23-\frac13=\frac13,\quad
P(X=0,Y=1)=\frac12-\frac13=\frac16,\quad
P(X=0,Y=2)=\frac13-\frac16=\frac16.$$
故联合频率表为
$P(0,1)=P(0,2)=\frac16$，$P(1,1)=P(1,2)=\frac13$。
各格均等于边缘概率之积，故 $X,Y$ 独立；
从而 $P(X=k\mid Y=1)=P(X=k)$，即 $k=0$ 为 $\frac13$、
$k=1$ 为 $\frac23$。

原题只给出分布函数 $F_X,F_Y$ 而未显式写出 $X,Y$ 的支撑；从阶梯分布可知
$X$ 几乎必然取值于 $\{0,1\}$、$Y$ 几乎必然取值于 $\{1,2\}$。
建模约定：以 `Fin 2 × Fin 2` 表示 $(X,Y)\in\{0,1\}\times\{1,2\}$，
第一坐标对应 $X$ 的取值（$0,1$），第二坐标 $0,1$ 对应 $Y$ 的取值
（$1,2$）。`joint35` 为下表给出的联合分布测度。
-/

/-- 联合频率表中状态 `p : Fin 2 × Fin 2` 的概率权重。 -/
noncomputable def weight35 (p : Fin 2 × Fin 2) : ℝ :=
  if p.1 = 0 then (1 : ℝ) / 6 else (1 : ℝ) / 3

/-- 联合分布测度 $P(X=i,Y=j)$（$i\in\{0,1\}$，$j\in\{1,2\}$）。 -/
noncomputable def joint35 : Measure (Fin 2 × Fin 2) :=
  ∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight35 p) • Measure.dirac p

/-- 状态 `p` 对应的 $X$ 取值（$0$ 或 $1$）。 -/
def xVal35 (p : Fin 2 × Fin 2) : ℝ :=
  if p.1 = 0 then 0 else 1

/-- 状态 `p` 对应的 $Y$ 取值（$1$ 或 $2$）。 -/
def yVal35 (p : Fin 2 × Fin 2) : ℝ :=
  if p.2 = 0 then 1 else 2

/-- $X$ 的分布函数（题面分段函数）。 -/
noncomputable def cdfX35 (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x < 1 then (1 : ℝ) / 3 else 1

/-- $Y$ 的分布函数（题面分段函数）。 -/
noncomputable def cdfY35 (y : ℝ) : ℝ :=
  if y < 1 then 0 else if y < 2 then (1 : ℝ) / 2 else 1

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb35 (A B : Set (Fin 2 × Fin 2)) : ℝ :=
  joint35.real (A ∩ B) / joint35.real B

end

end awesome_exams.ma212.midterm.y2021_spring.p3_5
