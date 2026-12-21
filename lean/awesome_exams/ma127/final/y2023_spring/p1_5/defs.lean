module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-5 的给定对象

题面考察极坐标累次积分
$$\int_{0}^{\frac{\pi}{4}}\int_{0}^{2\cos\theta}
f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$$
与四个直角坐标累次积分选项之间的关系。

极坐标区域对应平面区域
$$D=\{0\le \theta\le\pi/4,\ 0\le r\le 2\cos\theta\},$$
即 $0\le x\le1,\ 0\le y\le x$ 与 $1\le x\le2,\ 0\le y\le\sqrt{2x-x^2}$
的并，故选项 (D) 与 `polarIntegral15` 恒等（对连续 $f$）。
各选项按题面表达式逐项写成函数。
-/

/-- 选项 (A) 的迭代积分。 -/
noncomputable def optionA15 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ∫ x in y..(Real.sqrt (2 * y - y ^ 2)), f x y

/-- 选项 (B) 的迭代积分。 -/
noncomputable def optionB15 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ∫ x in (1 - Real.sqrt (1 - y ^ 2))..y, f x y

/-- 选项 (C) 的迭代积分。 -/
noncomputable def optionC15 (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ∫ y in (-x)..x, f x y) +
    ∫ x in (1 : ℝ)..2,
      ∫ y in (-Real.sqrt (2 * x - x ^ 2))..(Real.sqrt (2 * x - x ^ 2)), f x y

/-- 选项 (D) 的迭代积分。 -/
noncomputable def optionD15 (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, f x y) +
    ∫ x in (1 : ℝ)..2,
      ∫ y in (0 : ℝ)..(Real.sqrt (2 * x - x ^ 2)), f x y

/-- 题中的极坐标累次积分。 -/
noncomputable def polarIntegral15 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 4),
    ∫ r in (0 : ℝ)..(2 * Real.cos θ),
      f (r * Real.cos θ) (r * Real.sin θ) * r

/-- $f:\mathbb R^2\to\mathbb R$ 连续。 -/
def Continuous2_15 (f : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => f p.1 p.2)

end

end awesome_exams.ma127.final.y2023_spring.p1_5
