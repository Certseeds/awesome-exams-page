module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_7

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-7 的给定对象

原题面：离散型随机变量 $X,Y$ 独立，且
$P\{X=k\}=P\{Y=k\}=\frac{k+1}{3}$（$k=0,1$），
求 $P\{X=Y\}$。

独立核算与答案：$P(X=0)=P(Y=0)=1/3$，
$P(X=1)=P(Y=1)=2/3$。由独立性
$$P(X=Y)=P(X=0)P(Y=0)+P(X=1)P(Y=1)
=\frac19+\frac49=\frac59.$$

建模约定：状态空间 `Fin 2 × Fin 2` 的第一坐标表示 $X\in\{0,1\}$，
第二坐标表示 $Y\in\{0,1\}$，联合权重为两个边缘概率之积。
-/

/-- $X$ 的边缘分布律 $(k+1)/3$（$k=0,1$）。 -/
noncomputable def pX27 : Fin 2 → ℝ := ![((1 : ℝ) / 3), ((2 : ℝ) / 3)]

/-- $Y$ 的边缘分布律 $(k+1)/3$（$k=0,1$）。 -/
noncomputable def pY27 : Fin 2 → ℝ := ![((1 : ℝ) / 3), ((2 : ℝ) / 3)]

/-- 独立变量的联合权重。 -/
noncomputable def weight27 (p : Fin 2 × Fin 2) : ℝ :=
  pX27 p.1 * pY27 p.2

/-- 联合分布测度。 -/
noncomputable def joint27 : Measure (Fin 2 × Fin 2) :=
  ∑ p : Fin 2 × Fin 2, ENNReal.ofReal (weight27 p) • Measure.dirac p

end

end awesome_exams.ma212.midterm.y2022_fall.p2_7
