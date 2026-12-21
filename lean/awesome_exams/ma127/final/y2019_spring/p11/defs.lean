module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p11

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 第 11 题（旋度通量）的给定对象

题面：计算
$$\iint_S \nabla\times(4x\,\mathbf j)\cdot\mathbf n\,d\sigma,$$
其中 $S$ 为上半球面 $x^2+y^2+z^2=16,\ z\ge0$，
$\mathbf n$ 为指向远离原点的单位法向量。

将 $\mathbf F=(0,4x,0)$ 看作 $\mathbb R^3$ 上向量场，其旋度按标准公式
$$\nabla\times(P,Q,R)=
  \left(\partial_yR-\partial_zQ,\ \partial_zP-\partial_xR,\
    \partial_xQ-\partial_yP\right).$$
上半球面参数化为（$\theta\in[0,2\pi],\ \varphi\in[0,\pi/2]$）
$$r(\theta,\varphi)=
 (4\sin\varphi\cos\theta,\ 4\sin\varphi\sin\theta,\ 4\cos\varphi).$$
有向面积向量元取 $r_\varphi\times r_\theta$
（指向远离原点的外侧）；通量积分为
$$\int_0^{\pi/2}\int_0^{2\pi}
  (\nabla\times\mathbf F)(r(\theta,\varphi))
  \cdot\bigl(r_\varphi\times r_\theta\bigr)\,d\theta\,d\varphi.$$

说明：参考答案算出 $\nabla\times(4x\,\mathbf j)=4\mathbf k$ 正确，
但中间把 $\mathbf n$ 当作常向量 $\mathbf k$ 而写 $4\iint_S d\sigma=64\pi$
（半球面积实为 $2\pi\cdot4^2=32\pi$，且 $\mathbf k\cdot\mathbf n=z/4$ 并非常数）。
按题意 $S$ 为半径 $4$ 的上半球面、$\mathbf n$ 为向外单位法向量，正确结果为
$$\iint_S 4\mathbf k\cdot\mathbf n\,d\sigma
  =\iint_S z\,d\sigma
  =4\int_0^{2\pi}\int_0^{\pi/2}\cos\varphi\sin\varphi\,16\,d\varphi\,d\theta
  =64\pi.$$
（用散度定理：封闭半球与底面圆盘通量之和为零，底面通量为
$-4\cdot16\pi=-64\pi$，故半球面通量为 $64\pi$。）最终答案 $64\pi$ 正确。
-/

/-- $\mathbb R^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 $i$ 个坐标方向的标准基向量。 -/
def basisVec11 (i : Fin 3) : Point3 :=
  Pi.single i 1

/-- 函数 `F` 沿第 `i` 个坐标方向的偏导数。 -/
noncomputable def partialDeriv11 (F : Point3 → ℝ) (i : Fin 3) (p : Point3) : ℝ :=
  fderiv ℝ F p (basisVec11 i)

/-- 向量场 $\mathbf F=(0,4x,0)$ 的 $x$ 分量。 -/
def P11 : Point3 → ℝ := fun _ => 0

/-- 向量场 $\mathbf F=(0,4x,0)$ 的 $y$ 分量。 -/
def Q11 (p : Point3) : ℝ := 4 * p 0

/-- 向量场 $\mathbf F=(0,4x,0)$ 的 $z$ 分量。 -/
def R11 : Point3 → ℝ := fun _ => 0

/-- 向量场 $(P,Q,R)$ 的旋度。 -/
noncomputable def curl11 (p : Point3) : Point3 :=
  ![partialDeriv11 R11 1 p - partialDeriv11 Q11 2 p,
    partialDeriv11 P11 2 p - partialDeriv11 R11 0 p,
    partialDeriv11 Q11 0 p - partialDeriv11 P11 1 p]

/-- 半径 $4$ 的上半球面参数化
$r(\theta,\varphi)=(4\sin\varphi\cos\theta,4\sin\varphi\sin\theta,4\cos\varphi)$。 -/
noncomputable def spherePoint11 (θ φ : ℝ) : Point3 :=
  ![4 * Real.sin φ * Real.cos θ,
    4 * Real.sin φ * Real.sin θ,
    4 * Real.cos φ]

/-- 参数化对 $\theta$ 的偏导 $\partial_\theta r$。 -/
noncomputable def partialTheta11 (θ φ : ℝ) : Point3 :=
  fun i => deriv (fun s : ℝ => spherePoint11 s φ i) θ

/-- 参数化对 $\varphi$ 的偏导 $\partial_\varphi r$。 -/
noncomputable def partialPhi11 (θ φ : ℝ) : Point3 :=
  fun i => deriv (fun s : ℝ => spherePoint11 θ s i) φ

/-- $\mathbb R^3$ 中两向量的叉积。 -/
def cross11 (u v : Point3) : Point3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- $\mathbb R^3$ 中两向量的标准内积。 -/
def dot11 (u v : Point3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 上半球面的外法向有向面积向量元 $r_\varphi\times r_\theta$。 -/
noncomputable def orientedAreaElement11 (θ φ : ℝ) : Point3 :=
  cross11 (partialPhi11 θ φ) (partialTheta11 θ φ)

/-- 第 11 题通量积分的被积函数
$(\nabla\times\mathbf F)(r)\cdot(r_\varphi\times r_\theta)$。 -/
noncomputable def fluxIntegrand11 (θ φ : ℝ) : ℝ :=
  dot11 (curl11 (spherePoint11 θ φ)) (orientedAreaElement11 θ φ)

/-- 第 11 题在 $S$ 上的通量积分。 -/
noncomputable def flux11 : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2),
    ∫ θ in (0 : ℝ)..(2 * Real.pi), fluxIntegrand11 θ φ

end

end awesome_exams.ma127.final.y2019_spring.p11
