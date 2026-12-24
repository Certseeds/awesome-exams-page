module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-7 的给定对象

原题面：假设 $X,X_1,X_2,\cdots,X_{10}$ 是来自正态总体 $N(0,\sigma^2)$ 的样本，
$Y^2=\frac1{10}\sum_{i=1}^{10}X_i^2$，则 $X/Y$ 服从的分布及参数为 ______。

独立核算：$X,X_1,\ldots,X_{10}$ 独立同分布于 $N(0,\sigma^2)$，故
$X/\sigma\sim N(0,1)$，且
$V:=\sum_{i=1}^{10}(X_i/\sigma)^2\sim\chi^2(10)$，二者独立。于是
$$\frac{X}{Y}=\frac{X/\sigma}{\sqrt{V/10}}\sim t(10),$$
即服从自由度为 $10$ 的 $t$ 分布。答案：$t(10)$。
-/

/-- 正态总体方差 $\sigma^2$ 对应的非负实数参数。 -/
noncomputable def normalVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- 自由度 $\nu>0$ 的学生 $t$ 分布密度函数：
$$\frac{\Gamma((\nu+1)/2)}{\sqrt{\nu\pi}\,\Gamma(\nu/2)}
\left(1+\frac{x^2}{\nu}\right)^{-(\nu+1)/2}.$$ -/
noncomputable def studentTPDFReal (ν x : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) /
      (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)) *
    (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2)

/-- 自由度 $\nu$ 的学生 $t$ 分布测度（由上面的显式密度定义）。 -/
noncomputable def studentTMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (studentTPDFReal ν x))

/-- 第 2-7 题中的比率 $X/Y$，其中 $X=Z_0$，
$Y=\sqrt{\frac1{10}\sum_{i=1}^{10}Z_i^2}$（$Z_i=X_i$）。 -/
noncomputable def ratio27 {Ω : Type*} (Z : Fin 11 → Ω → ℝ) (ω : Ω) : ℝ :=
  Z 0 ω / Real.sqrt ((1 / 10 : ℝ) * ∑ i : Fin 10, (Z (Fin.succ i) ω) ^ 2)

end

end awesome_exams.ma212.final.y2021_fall.p2_7
