module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 2-1 的给定对象

原题面：设 $R:(x-1)^2+y^2\le1$，则二重积分
$\iint_R f(x,y)\,dA$ 不等于下列哪一个？
(A) $\int_0^2\int_{-\sqrt{2x-x^2}}^{\sqrt{2x-x^2}}f(x,y)\,dy\,dx$
(B) $\int_{-1}^1\int_{1-\sqrt{1-y^2}}^{1+\sqrt{1-y^2}}f(x,y)\,dx\,dy$
(C) $\int_0^{2\pi}\int_0^1f(1+r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$
(D) $\int_0^{2\pi}\int_0^{2\cos\theta}f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$

形式化口径：
- `diskIntegral2_1` 定义为区域 $R$ 上的真实二维 Lebesgue 积分
  $\iint_R f(x,y)\,dA$；
- 四个选项对应的迭代积分分别记为 `optionA2_1`、`optionB2_1`、
  `optionC2_1`、`optionD2_1`；
- 选项 (A)、(B)、(C) 均给出区域 $R$ 上的二重积分，而 (D) 的极坐标积分区域
  并非圆盘 $R$（对 $f\equiv1$，其值为 $2\pi$，而圆盘面积为 $\pi$）。
-/

/-- 题设圆盘区域 $R:\ (x-1)^2+y^2\le1$。 -/
def region2_1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}

/-- 区域 $R$ 上的二重积分 $\iint_R f(x,y)\,dA$（二维 Lebesgue 积分）。 -/
noncomputable def diskIntegral2_1 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in region2_1, f p.1 p.2

/-- 选项 (A) 的迭代积分。 -/
noncomputable def optionA2_1 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..2,
    ∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)), f x y

/-- 选项 (B) 的迭代积分。 -/
noncomputable def optionB2_1 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1,
    ∫ x in (1 - Real.sqrt (1 - y ^ 2))..(1 + Real.sqrt (1 - y ^ 2)), f x y

/-- 选项 (C) 的极坐标迭代积分。 -/
noncomputable def optionC2_1 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..1,
      f (1 + r * Real.cos θ) (r * Real.sin θ) * r

/-- 选项 (D) 的极坐标迭代积分。 -/
noncomputable def optionD2_1 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..(2 * Real.cos θ),
      f (r * Real.cos θ) (r * Real.sin θ) * r

/-- $f:\mathbb R^2\to\mathbb R$ 连续。 -/
def Continuous2_1 (f : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => f p.1 p.2)

end

end awesome_exams.ma127.final.y2020_spring.p2_1
