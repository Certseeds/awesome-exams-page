module

public import awesome_exams.ma102a.final.y2023_spring.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p2

@[expose] public section

/-!
# MA102a 2023 春 期末 第 2 题

原题面：

- 2-1：于平面上给定三个不在同一直线上的点 $(x_i,y_i),~i=1,2,3$，
  用多元函数求极值的方法，求点 $(x^*,y^*)$，使其到给定三点的距离的平方和最小；
- 2-2：于平面上给定点 $(0.5,-0.2),(-0.3,0.5),(-0.2,-0.3)$，
  用拉格朗日乘数法，求椭圆周 $\frac{x^2}{4}+y^2=1$ 上的点到给定三个点的
  距离平方和的最大值与最小值。

形式化约定：

- 2-1 命题：三点不共线时，重心是目标函数 $F_{21}$ 的全局极小点，
  且为唯一极小点。
- 2-2 命题：椭圆周上目标函数 $G_{22}$ 的取值范围为
  $[\frac{94}{25},\frac{319}{25}]$，最大值 $\frac{319}{25}$ 恰在 $(\pm2,0)$ 取得，
  最小值 $\frac{94}{25}$ 恰在 $(0,\pm1)$ 取得。
-/

/-- 2-1：到三定点的距离平方和的最小点（唯一）是三点重心。 -/
abbrev p2_1_stmt : Prop :=
  ∀ p₁ p₂ p₃ : P2, ¬ collinear p₁ p₂ p₃ →
    (∀ p : P2, F21 p₁ p₂ p₃ (centroid p₁ p₂ p₃) ≤ F21 p₁ p₂ p₃ p) ∧
    (∀ p : P2, F21 p₁ p₂ p₃ p = F21 p₁ p₂ p₃ (centroid p₁ p₂ p₃) →
      p = centroid p₁ p₂ p₃)

/-- 2-2：椭圆周上距离平方和的最大值与最小值及取到点。 -/
abbrev p2_2_stmt : Prop :=
  (∀ p ∈ ellipse22, (94 : ℝ) / 25 ≤ G22 p ∧ G22 p ≤ (319 : ℝ) / 25) ∧
  (∀ p ∈ ellipse22, G22 p = (319 : ℝ) / 25 ↔
    (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = -2 ∧ p.2 = 0)) ∧
  (∀ p ∈ ellipse22, G22 p = (94 : ℝ) / 25 ↔
    (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = -1))

/-- 第 2 题：两个小题的结论同时成立。 -/
abbrev p2_stmt : Prop :=
  p2_1_stmt ∧ p2_2_stmt

end

end awesome_exams.ma102a.final.y2023_spring.p2
