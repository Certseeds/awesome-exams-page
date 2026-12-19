module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p4

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 4 题（求导与高阶导数）的给定对象

原题面：设函数 $f(x)=(x^2+1)^{\ln x}$，$g(x)=\sin(x^2)$，计算 $f'(x)$ 和 $g^{(50)}(0)$。

编码约定：
- $f$ 的定义域要求 $x>0$（因为 $\ln x$ 及实幂底数正性），用 `Real.rpow` 表示实幂；
- $g$ 在整个实轴上定义，$g^{(50)}(0)$ 用 Mathlib 的 `iteratedDeriv 50 g 0` 表示。
-/

/-- 第 4 题中的函数 $f(x)=(x^2+1)^{\ln x}$（定义域 $x>0$）。 -/
noncomputable def f4 (x : ℝ) : ℝ :=
  Real.rpow (x ^ 2 + 1) (Real.log x)

/-- 第 4 题中的函数 $g(x)=\sin(x^2)$。 -/
noncomputable def g4 (x : ℝ) : ℝ :=
  Real.sin (x ^ 2)

end

end awesome_exams.ma101a.final.y2021_fall.p4
