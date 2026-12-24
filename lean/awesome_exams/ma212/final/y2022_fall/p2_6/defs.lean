module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-6 的给定概念

原题面：设 $(X,Y)$ 服从分布 $N(3,1,1^2,1^2,0)$，令 $U=X+Y,\ V=X-Y$，
则 $(U,V)$ 服从分布 $\underline{\quad\quad\quad}$。

独立计算：题面记号 $N(\mu_1,\mu_2;\sigma_1^2,\sigma_2^2;\rho)$ 表示二元正态分布，
这里 $\mu_1=3,\ \mu_2=1,\ \sigma_1^2=\sigma_2^2=1,\ \rho=0$（即 $X,Y$ 独立）。
于是
- $E[U]=3+1=4$，$D[U]=1+1=2$；
- $E[V]=3-1=2$，$D[V]=1+1=2$；
- $\operatorname{Cov}(U,V)=\operatorname{Cov}(X+Y,X-Y)
  =D[X]-D[Y]=1-1=0$。
由于 $(U,V)$ 是 $(X,Y)$ 的可逆线性变换，仍为二元正态；协方差为 $0$
意味着相关系数 $\rho_{UV}=0$。因此
$$(U,V)\sim N(4,2,2,2,0)$$
（均值 $4,2$，方差 $2,2$，相关系数 $0$）。

形式化约定：用显式二元正态密度严格定义 `bivariateNormal m1 m2 v1 v2 rho`
（其中 `v1,v2` 直接是方差参数）；命题断言 $(X,Y)$ 的分布经线性映射
$(x,y)\mapsto(x+y,x-y)$ 推前后等于 `bivariateNormal 4 2 2 2 0`。
-/

/-- 二元正态分布 $N(m_1,m_2;v_1,v_2;\rho)$ 的密度（`v1`,`v2` 为方差参数）。 -/
noncomputable def bivariateNormalPDF
    (m1 m2 v1 v2 rho x y : ℝ) : ℝ :=
  if 0 < v1 ∧ 0 < v2 ∧ rho ^ 2 < 1 then
    1 / (2 * Real.pi * Real.sqrt (v1 * v2) * Real.sqrt (1 - rho ^ 2)) *
      Real.exp (-(1 / (2 * (1 - rho ^ 2))) *
        ((x - m1) ^ 2 / v1 -
          2 * rho * (x - m1) * (y - m2) / Real.sqrt (v1 * v2) +
          (y - m2) ^ 2 / v2))
  else 0

/-- 二维正态分布测度 $N(m_1,m_2;v_1,v_2;\rho)$，由上述密度关于平面 Lebesgue 测度诱导。 -/
noncomputable def bivariateNormal
    (m1 m2 v1 v2 rho : ℝ) : Measure (ℝ × ℝ) :=
  MeasureTheory.volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (bivariateNormalPDF m1 m2 v1 v2 rho p.1 p.2))

end

end awesome_exams.ma212.final.y2022_fall.p2_6
