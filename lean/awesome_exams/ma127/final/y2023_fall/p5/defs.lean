module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p5

@[expose] public section

/-!
# MA127 2023 秋 期末 第五题的给定对象

题面：用 Lagrange 乘子法求函数
$f(x,y,z)=x^{5/2}+y^{5/2}+z^{5/2}$
在球面 $x^2+y^2+z^2=1$ 上的最小值与最大值
（题面把函数名误写为 $f'$，这里按 $f$ 处理）。

建模说明（重要）：
- 实指数幂 $x^{5/2}$ 在 $x<0$ 时没有通常的实数值，
  因此 $f(x,y,z)=x^{5/2}+y^{5/2}+z^{5/2}$ 的自然实定义域要求
  $x,y,z\ge0$。故把约束区域取为球面与第一卦限（含坐标平面边界）的交
  `domain5 = {x^2+y^2+z^2=1, x≥0, y≥0, z≥0}`，
  并用 `Real.rpow` 定义 $f5$（在非负坐标上即初等实幂 $x^{5/2}$）。
- 在这个自然定义域上：
  最小值在 $(1/\sqrt3,1/\sqrt3,1/\sqrt3)$ 取得，等于
  $3^{-1/4}=1/\sqrt{\sqrt3}$；
  最大值在坐标轴端点 $(1,0,0),(0,1,0),(0,0,1)$ 取得，等于 $1$。
- 若改为在整个球面上用对称延拓 $|x|^{5/2}+|y|^{5/2}+|z|^{5/2}$，
  最大值与最小值仍分别为 $1$ 与 $3^{-1/4}$，只是还要计入坐标变号得到的极值点；
  本文件采用题面字面实幂的自然定义域口径。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 单位球面 $x^2+y^2+z^2=1$。 -/
def sphere5 : Set P3 :=
  {p : P3 | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1}

/-- 第一卦限 $\{(x,y,z):x\ge0,\ y\ge0,\ z\ge0\}$。 -/
def octant5 : Set P3 :=
  {p : P3 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2}

/-- 题设函数 $f$ 的自然实定义域：球面与第一卦限的交。 -/
def domain5 : Set P3 :=
  {p : P3 | p ∈ sphere5 ∧ p ∈ octant5}

/-- 指数 $5/2$。 -/
noncomputable def exponent5 : ℝ :=
  5 / 2

/-- 题设函数 $f(x,y,z)=x^{5/2}+y^{5/2}+z^{5/2}$。 -/
noncomputable def f5 (p : P3) : ℝ :=
  p 0 ^ exponent5 + p 1 ^ exponent5 + p 2 ^ exponent5

/-- 最小值 $3^{-1/4}=1/\sqrt{\sqrt3}$。 -/
noncomputable def minValue5 : ℝ :=
  1 / Real.sqrt (Real.sqrt 3)

/-- 最大值 $1$。 -/
def maxValue5 : ℝ :=
  1

/-- 最小值点 $(1/\sqrt3,1/\sqrt3,1/\sqrt3)$。 -/
noncomputable def minPoint5 : P3 :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- 最大值点 $(1,0,0)$。 -/
def maxPoint5a : P3 :=
  ![1, 0, 0]

/-- 最大值点 $(0,1,0)$。 -/
def maxPoint5b : P3 :=
  ![0, 1, 0]

/-- 最大值点 $(0,0,1)$。 -/
def maxPoint5c : P3 :=
  ![0, 0, 1]

end

end awesome_exams.ma127.final.y2023_fall.p5
