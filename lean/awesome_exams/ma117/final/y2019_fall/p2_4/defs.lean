module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_4

@[expose] public section

/-!
# MA117 2019 秋 期末 第 2(4) 题（选择题）

题面：函数
$$f(x)=\frac{\ln|x|}{|x-1|}\sin x$$
有哪些间断点？选项：
(A) $1$ 个可去间断点和 $1$ 个跳跃间断点；
(B) $2$ 个可去间断点；
(C) $1$ 个可去间断点和 $1$ 个无穷间断点；
(D) $2$ 个跳跃间断点。

正确选项为 (A)。题面函数在 $x=0$（$\ln 0$ 无意义）与 $x=1$（分母为零）
处无定义：
- $x=0$ 处，$\sin x\sim x$，$x\ln|x|\to0$，故极限存在且为 $0$，
  是可去间断点；
- $x=1$ 处，左极限为 $-\sin 1$，右极限为 $\sin 1$，
  两侧极限存在且不等，是跳跃间断点；
- 其余点连续。

形式化约定：为避免 Lean 中 `Real.log 0 = 0`、实数除以零返回 `0` 的
默认约定干扰，间断点分类完全用删心/单侧极限表达；
`choice24` 在 $0,1$ 处的取值不参与命题。
-/

/-- 第 2(4) 题所给函数 $f(x)=\frac{\ln|x|}{|x-1|}\sin x$（总函数延拓）。 -/
noncomputable def choice24 (x : ℝ) : ℝ :=
  Real.log |x| / |x - 1| * Real.sin x

end

end awesome_exams.ma117.final.y2019_fall.p2_4
