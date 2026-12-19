module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p4

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 4 题的给定对象：单位圆内接等腰三角形的面积函数

原题面：求单位圆的内接等腰三角形面积的最大可能值。

参数化说明：单位圆内接等腰三角形必有两条等长边，设它们交于圆周上的顶点。
该三角形的对称轴是底边的垂直平分线；弦的垂直平分线经过圆心，故对称轴是经过
顶点与圆心的直径。由旋转不变性，不妨把顶点转到 $(1,0)$。于是另外两个顶点关于
$x$ 轴对称，可写成 $(\cos\theta,\pm\sin\theta)$，$\theta\in[0,\pi]$。
此时底边长为 $2\sin\theta$，高为 $1-\cos\theta$，面积为
$$A(\theta)=\frac12\cdot 2\sin\theta\cdot(1-\cos\theta)
=\sin\theta(1-\cos\theta).$$
该参数化覆盖所有单位圆内接等腰三角形（包括退化的 $\theta=0,\pi$ 情形）。
-/

/-- 单位圆内接等腰三角形按上述参数化得到的面积函数
$A(\theta)=\sin\theta(1-\cos\theta)$。 -/
noncomputable def area (θ : ℝ) : ℝ := Real.sin θ * (1 - Real.cos θ)

end

end awesome_exams.ma101a.final.y2023_fall.p4
