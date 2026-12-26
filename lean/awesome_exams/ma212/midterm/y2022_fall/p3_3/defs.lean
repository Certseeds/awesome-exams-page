module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-3 的给定对象

原题面：房间有 3 扇同样大小的窗，只有 1 扇开着。一只鸟从开着的窗
飞入房间，只能从开着的窗飞出。鸟无记忆地随机飞向各窗。
(1) 记 $X$ 为鸟飞出房间所需的尝试次数，求 $X$ 的分布律；
(2) 主人称他养的鸟有记忆，不会两次尝试同一扇窗。记 $Y$ 为该聪明鸟
飞出房间所需的尝试次数；若确如主人所言，求 $Y$ 的分布律；
(3) 求 $X<Y$ 的概率。

独立核算与答案：
(1) 每次独立地以概率 $1/3$ 飞向开着的窗，故
$$P(X=k)=\left(\frac13\right)\left(\frac23\right)^{k-1},\qquad k\ge1.$$
(2) 不重复尝试且三扇窗中只有一扇开着，故 $Y$ 在 $\{1,2,3\}$
上等可能：
$$P(Y=k)=\frac13,\qquad k=1,2,3.$$
(3) 题面未明说 $X$ 与 $Y$ 的联合分布；按独立假设（两种情形独立），
$$P(X<Y)=\sum_{y=1}^3 P(Y=y)P(X<y)
=0+\frac13\cdot\frac13+\frac13\left(\frac13+\frac29\right)
=\frac19+\frac5{27}=\frac8{27}.$$
若二者不独立，仅凭边缘分布无法确定 $P(X<Y)$。

建模约定：`geomMeasure33` 在 $\mathbb N$ 上以质量
$\frac13(2/3)^k$ 放在 $k+1$（$k=0,1,\dots$）处；
`yMeasure33` 为 $\mathrm{Fin}\,3$ 上的均匀测度（取值 $k+1$）；
`pairMeasure33` 为二者乘积测度（独立假设）。
-/

/-- $X$ 的分布测度：$P(X=k+1)=\frac13(\frac23)^k$（$k\ge0$）。 -/
noncomputable def geomMeasure33 : Measure ℕ :=
  Measure.sum (fun k : ℕ =>
    ENNReal.ofReal ((1 : ℝ) / 3 * ((2 : ℝ) / 3) ^ k) • Measure.dirac (k + 1))

/-- $Y$ 的分布测度：$\{1,2,3\}$ 上均匀（用 $\mathrm{Fin}\,3$ 编号）。 -/
noncomputable def yMeasure33 : Measure (Fin 3) :=
  Measure.uniformOfFinset Finset.univ

/-- $\mathrm{Fin}\,3$ 中的编号对应的 $Y$ 取值（$j+1$）。 -/
def yVal33 (j : Fin 3) : ℕ := (j : ℕ) + 1

/-- 独立假设下的 $(X,Y)$ 联合测度。 -/
noncomputable def pairMeasure33 : Measure (ℕ × Fin 3) :=
  geomMeasure33.prod yMeasure33

end

end awesome_exams.ma212.midterm.y2022_fall.p3_3
