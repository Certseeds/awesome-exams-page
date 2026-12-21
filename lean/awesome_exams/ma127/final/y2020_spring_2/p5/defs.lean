module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p5

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）5 的给定对象

空间曲线 $r(t)=(\cos^3 t,\sin^3 t,0)$（$0<t<\frac\pi2$），
及其单位切向量、曲率与主单位法向量。

对正则曲线 $r(t)$，定义：
- 切向量 $r'(t)$（按分量求导）；
- 单位切向量 $T(t)=\dfrac{r'(t)}{|r'(t)|}$；
- 曲率 $\kappa(t)=\dfrac{|T'(t)|}{|r'(t)|}$；
- 主单位法向量 $N(t)=\dfrac{T'(t)}{|T'(t)|}$（当 $T'(t)\ne0$）。
-/

/-- $\mathbb R^3$ 中的向量。 -/
abbrev P3 := Fin 3 → ℝ

/-- 曲线 $r(t)=(\cos^3 t,\sin^3 t,0)$。 -/
noncomputable def curve5 (t : ℝ) : P3 :=
  ![((Real.cos t) ^ 3), ((Real.sin t) ^ 3), 0]

/-- 向量值函数按分量求导。 -/
noncomputable def derivVec5 (r : ℝ → P3) (t : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => r s i) t

/-- $\mathbb R^3$ 中的欧氏范数。 -/
noncomputable def normV5 (v : P3) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 曲线在参数 $t$ 处的单位切向量。 -/
noncomputable def unitTangent5 (t : ℝ) : P3 :=
  (1 / normV5 (derivVec5 curve5 t)) • derivVec5 curve5 t

/-- 曲线在参数 $t$ 处的曲率 $\kappa=|T'|/|r'|$。 -/
noncomputable def curvature5 (t : ℝ) : ℝ :=
  normV5 (derivVec5 unitTangent5 t) / normV5 (derivVec5 curve5 t)

/-- 曲线在参数 $t$ 处的主单位法向量 $N=T'/|T'|$。 -/
noncomputable def principalNormal5 (t : ℝ) : P3 :=
  (1 / normV5 (derivVec5 unitTangent5 t)) • derivVec5 unitTangent5 t

/-- 主单位法向量的候选值 $(\sin t,\cos t,0)$。 -/
noncomputable def expectedNormal5 (t : ℝ) : P3 :=
  ![Real.sin t, Real.cos t, 0]

end

end awesome_exams.ma127.final.y2020_spring_2.p5
