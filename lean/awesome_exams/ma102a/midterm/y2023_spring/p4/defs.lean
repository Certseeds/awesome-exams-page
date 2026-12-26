module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p4

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期中 第四题 的给定对象

原题面：设平面点集 $D=\{(x,y)\mid y^2\le x\le 2-y,\ 0\le y\le 1\}$，
求 $D$ 绕 $x$ 轴旋转一周形成的空间旋转体 $\Omega$ 的体积与表面积。

体积建模：
- 平面区域 `region4` 写作 $\{y^2\le x,\ x\le 2-y,\ 0\le y\}$；
  题面中的 $y\le 1$ 自动成立：由 $y^2\le 2-y$ 得 $y^2+y\le 2$，
  若 $y>1$ 则 $y^2+y>2$ 矛盾，故 $0\le y\le 1$ 与题面完全等价。
- 旋转体 `omega4` 为空间点 $(x,u,v)$ 的集合，满足 $(x,\sqrt{u^2+v^2})\in D$，
  即截面为以 $x$ 轴为中心的圆盘。

表面积建模（旋转曲面第一型曲面积分，Fubini 化简）：
- 母线一 $x=y^2$（$0\le y\le 1$）参数化：$r_1(t,\varphi)=(t^2,t\cos\varphi,t\sin\varphi)$，
  $\partial_t r_1=(2t,\cos\varphi,\sin\varphi)$，
  $\partial_\varphi r_1=(0,-t\sin\varphi,t\cos\varphi)$，
  $\|\partial_t r_1\times\partial_\varphi r_1\|=\sqrt{t^2+4t^4}=t\sqrt{4t^2+1}$（$t\ge0$）。
  对 $\varphi\in[0,2\pi]$ 用 Fubini 积出 $2\pi$，得 `surfArea1`。
- 母线二 $x=2-y$（$0\le y\le 1$）参数化：$r_2(t,\varphi)=(2-t,t\cos\varphi,t\sin\varphi)$，
  同理 $\|\partial_t r_2\times\partial_\varphi r_2\|=t\sqrt2$，对 $\varphi$ 积出得 `surfArea2`。
- $y=0$ 上线段在旋转轴 $x$ 轴上，旋转不产生表面积；总表面积为 `surfArea1 + surfArea2`。
-/

/-- 平面区域 $D=\{(x,y)\mid y^2\le x\le 2-y,\ 0\le y\}$（$y\le1$ 由不等式自动推出）。 -/
def region4 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ^ 2 ≤ p.1 ∧ p.1 ≤ 2 - p.2 ∧ 0 ≤ p.2}

/-- 旋转体 $\Omega$：空间点 $(x,u,v)$ 满足到 $x$ 轴距离 $\sqrt{u^2+v^2}$ 对应的 $(x,r)\in D$。 -/
def omega4 : Set (ℝ × (ℝ × ℝ)) :=
  {p : ℝ × (ℝ × ℝ) | (p.1, Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ∈ region4}

/-- 第一段旋转面的参数化 $r_1(t,\varphi)=(t^2,t\cos\varphi,t\sin\varphi)$（母线 $x=y^2$）。 -/
noncomputable def surf1 (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  (p.1 ^ 2, p.1 * Real.cos p.2, p.1 * Real.sin p.2)

/-- 第二段旋转面的参数化 $r_2(t,\varphi)=(2-t,t\cos\varphi,t\sin\varphi)$（母线 $x=2-y$）。 -/
noncomputable def surf2 (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  (2 - p.1, p.1 * Real.cos p.2, p.1 * Real.sin p.2)

/-- 第一段旋转面的面积：$\int_0^{2\pi}\int_0^1 t\sqrt{4t^2+1}\,dt\,d\varphi$ 经 Fubini 化简。 -/
noncomputable def surfArea1 : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * Real.pi) * (t * Real.sqrt (4 * t ^ 2 + 1))

/-- 第二段旋转面的面积：$\int_0^{2\pi}\int_0^1 t\sqrt2\,dt\,d\varphi$ 经 Fubini 化简。 -/
noncomputable def surfArea2 : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * Real.pi) * (t * Real.sqrt 2)

/-- 旋转体总表面积 $S=S_1+S_2$。 -/
noncomputable def surfAreaTotal : ℝ :=
  surfArea1 + surfArea2

end

end awesome_exams.ma102a.midterm.y2023_spring.p4
