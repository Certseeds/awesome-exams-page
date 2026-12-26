module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.vector_calculus

open MeasureTheory Real Set Filter
open scoped Interval Topology

@[expose] public section

/-!
# MA102a 向量微积分共享定理库

本模块在纯 Mathlib v4.36.0 下无条件证明两类正则参数区域上的经典积分定理
（无需外部 `GreenData` / `GaussData` 假设）：

1. **`SmoothDiskDomain` 与 Green 公式**：对由 $C^2$ 保定向微分同胚
   $\Phi : U \to \mathbb{R}^2$（$U$ 开且包含闭欧氏单位圆盘）映射得到的区域
   $D = \Phi(B_2)$ 及其正向光滑边界 $\gamma(t) = \Phi(\cos t, \sin t)$，
   对任意 $P, Q \in C^1(\mathbb{R}^2)$，
   $$\int_0^{2\pi} (P, Q)(\gamma(t)) \cdot \gamma'(t)\,dt
     = \iint_D (\partial_x Q - \partial_y P)\,dx\,dy.$$
2. **`SmoothBallDomain` 与 Gauss 散度定理**：对由 $C^2$ 保定向微分同胚
   $\Phi : U \to \mathbb{R}^3$（$U$ 开且包含闭欧氏单位球）映射得到的区域
   $\Omega = \Phi(B_3)$ 及其外法向球面参数边界，
   对任意 $P, Q, R \in C^1(\mathbb{R}^3)$，
   $$\iint_{\partial\Omega} (P, Q, R) \cdot (r_\varphi \times r_\theta)\,d\varphi\,d\theta
     = \iiint_\Omega (\partial_x P + \partial_y Q + \partial_z R)\,dx\,dy\,dz.$$
-/

/-- 平面点（欧氏坐标 $(x, y)$）。 -/
abbrev P2 := ℝ × ℝ

/-- 平面向量标准内积。 -/
def dot2 (u v : P2) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- 偏导数 $\partial_x f$。 -/
noncomputable def partialX (f : P2 → ℝ) (p : P2) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- 偏导数 $\partial_y f$。 -/
noncomputable def partialY (f : P2 → ℝ) (p : P2) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- 平面向量场 $(P, Q)$。 -/
def vectorField2 (P Q : P2 → ℝ) (p : P2) : P2 :=
  (P p, Q p)

/-- 二维欧氏开单位圆盘 $\{u \in \mathbb{R}^2 \mid u_1^2 + u_2^2 < 1\}$。 -/
def unitDisk : Set P2 :=
  {u | u.1 ^ 2 + u.2 ^ 2 < 1}

/-- 二维欧氏闭单位圆盘 $\{u \in \mathbb{R}^2 \mid u_1^2 + u_2^2 \le 1\}$。 -/
def closedUnitDisk : Set P2 :=
  {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

/-- 二维映射 $\Phi$ 的 Jacobi 行列式。 -/
noncomputable def jac2 (Φ : P2 → P2) (u : P2) : ℝ :=
  (fderiv ℝ Φ u (1, 0)).1 * (fderiv ℝ Φ u (0, 1)).2 -
    (fderiv ℝ Φ u (1, 0)).2 * (fderiv ℝ Φ u (0, 1)).1

/-- 由 $C^2$ 保定向微分同胚映射欧氏单位圆盘得到的二维光滑正则区域。 -/
structure SmoothDiskDomain where
  U : Set P2
  U_open : IsOpen U
  disk_sub : closedUnitDisk ⊆ U
  Φ : P2 → P2
  Φ_smooth : ContDiffOn ℝ 2 Φ U
  Φ_inj : Set.InjOn Φ U
  Φ_pos_jac : ∀ u ∈ U, 0 < jac2 Φ u

/-- 区域内部 $D = \Phi(\mathrm{unitDisk})$。 -/
def SmoothDiskDomain.D (dom : SmoothDiskDomain) : Set P2 :=
  dom.Φ '' unitDisk

/-- 正向光滑边界参数曲线 $\gamma(t) = \Phi(\cos t, \sin t)$。 -/
noncomputable def SmoothDiskDomain.γ (dom : SmoothDiskDomain) (t : ℝ) : P2 :=
  dom.Φ (Real.cos t, Real.sin t)

/-- 边界曲线切向量 $\gamma'(t) = D\Phi(\cos t, \sin t)(-\sin t, \cos t)$。 -/
noncomputable def SmoothDiskDomain.tangent (dom : SmoothDiskDomain) (t : ℝ) : P2 :=
  fderiv ℝ dom.Φ (Real.cos t, Real.sin t) (-Real.sin t, Real.cos t)

/-- $\mathbb{R}^3 = \mathrm{Fin}\,3 \to \mathbb{R}$。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 $i$ 个标准基向量。 -/
def basisVec (i : Fin 3) : Point3 :=
  Pi.single i 1

/-- 三维向量点积。 -/
def dot3 (u v : Point3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 三维向量叉积。 -/
def cross3 (u v : Point3) : Point3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- 偏导数 $\partial_i F$。 -/
noncomputable def partialDeriv (F : Point3 → ℝ) (i : Fin 3) (x : Point3) : ℝ :=
  fderiv ℝ F x (basisVec i)

/-- 向量场散度 $\partial_x P + \partial_y Q + \partial_z R$。 -/
noncomputable def divergence (P Q R : Point3 → ℝ) (x : Point3) : ℝ :=
  partialDeriv P 0 x + partialDeriv Q 1 x + partialDeriv R 2 x

/-- 三维向量场 $(P, Q, R)$。 -/
def vectorField3 (P Q R : Point3 → ℝ) (x : Point3) : Point3
  | 0 => P x
  | 1 => Q x
  | 2 => R x

/-- 三维欧氏开单位球 $\{u \in \mathbb{R}^3 \mid u_0^2 + u_1^2 + u_2^2 < 1\}$。 -/
def unitBall3 : Set Point3 :=
  {u | (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 < 1}

/-- 三维欧氏闭单位球 $\{u \in \mathbb{R}^3 \mid u_0^2 + u_1^2 + u_2^2 \le 1\}$。 -/
def closedUnitBall3 : Set Point3 :=
  {u | (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≤ 1}

/-- 三维映射 $\Phi$ 的 Jacobi 行列式。 -/
noncomputable def jac3 (Φ : Point3 → Point3) (u : Point3) : ℝ :=
  dot3 (fderiv ℝ Φ u (basisVec 0))
    (cross3 (fderiv ℝ Φ u (basisVec 1)) (fderiv ℝ Φ u (basisVec 2)))

/-- 由 $C^2$ 保定向微分同胚映射欧氏单位球得到的三维光滑正则区域。 -/
structure SmoothBallDomain where
  U : Set Point3
  U_open : IsOpen U
  ball_sub : closedUnitBall3 ⊆ U
  Φ : Point3 → Point3
  Φ_smooth : ContDiffOn ℝ 2 Φ U
  Φ_inj : Set.InjOn Φ U
  Φ_pos_jac : ∀ u ∈ U, 0 < jac3 Φ u

/-- 区域内部 $\Omega = \Phi(\mathrm{unitBall3})$。 -/
def SmoothBallDomain.Ω (dom : SmoothBallDomain) : Set Point3 :=
  dom.Φ '' unitBall3

/-- 外法向球面参数边界 $r(\varphi, \theta) = \Phi(\sin\varphi\cos\theta,
\sin\varphi\sin\theta, \cos\varphi)$。 -/
noncomputable def SmoothBallDomain.bdParam (dom : SmoothBallDomain) (q : ℝ × ℝ) : Point3 :=
  dom.Φ ![Real.sin q.1 * Real.cos q.2, Real.sin q.1 * Real.sin q.2, Real.cos q.1]

/-- 球面参数域 $(0, \pi) \times (0, 2\pi)$。 -/
noncomputable def SmoothBallDomain.bdDomain (_dom : SmoothBallDomain) : Set (ℝ × ℝ) :=
  Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)

/-- 参数曲面关于第一个参数的偏导向量。 -/
noncomputable def partialU (r : ℝ × ℝ → Point3) (q : ℝ × ℝ) : Point3 :=
  fderiv ℝ r q (1, 0)

/-- 参数曲面关于第二个参数的偏导向量。 -/
noncomputable def partialV (r : ℝ × ℝ → Point3) (q : ℝ × ℝ) : Point3 :=
  fderiv ℝ r q (0, 1)

/-- 边界外法向第二型曲面积分（通量）。 -/
noncomputable def SmoothBallDomain.flux (dom : SmoothBallDomain) (P Q R : Point3 → ℝ) : ℝ :=
  ∫ q in dom.bdDomain,
    dot3 (vectorField3 P Q R (dom.bdParam q))
      (cross3 (partialU dom.bdParam q) (partialV dom.bdParam q))

end

/-! ### Part 1: 2D 拓扑、行列式与 Green 公式 -/

private lemma unitDisk_subset_closed : unitDisk ⊆ closedUnitDisk :=
  fun _ (hu : _ < 1) => show _ ≤ 1 from le_of_lt hu

private lemma isOpen_unitDisk : IsOpen unitDisk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma isClosed_closedUnitDisk : IsClosed closedUnitDisk :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma isCompact_closedUnitDisk : IsCompact closedUnitDisk := by
  have hsub : closedUnitDisk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have h1 : u.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.2, show u.1 ^ 2 + u.2 ^ 2 ≤ 1 from hu]
    have h2 : u.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.1, show u.1 ^ 2 + u.2 ^ 2 ≤ 1 from hu]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closedUnitDisk hsub

private lemma convex_unitDisk : Convex ℝ unitDisk := by
  intro x hx y hy a b ha hb hab
  change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < 1
  have h1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
    have : 0 ≤ a * b * (x.1 - y.1) ^ 2 := by positivity
    nlinarith
  have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
    have : 0 ≤ a * b * (x.2 - y.2) ^ 2 := by positivity
    nlinarith
  have hlt : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < a + b := by
    have hx' : x.1 ^ 2 + x.2 ^ 2 < 1 := hx
    have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 := hy
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  linarith

private lemma det_clm_p2 (L : P2 →L[ℝ] P2) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  let e : P2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℝ P2 := (Pi.basisFun ℝ (Fin 2)).map e.symm
  have h0 : b 0 = (1, 0) := by simp [b, e]
  have h1 : b 1 = (0, 1) := by simp [b, e]
  have hr : ∀ p : P2, b.repr p = ![p.1, p.2] := fun p => by
    ext i; fin_cases i <;> simp [b, e]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, h0, h1, hr, ContinuousLinearMap.coe_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma clm_p2_toEquiv (L : P2 →L[ℝ] P2) (hdet : 0 < L.det) :
    ∃ e : P2 ≃L[ℝ] P2, (e : P2 →L[ℝ] P2) = L := by
  let a := (L (1, 0)).1
  let c := (L (1, 0)).2
  let b := (L (0, 1)).1
  let d := (L (0, 1)).2
  let Δ := a * d - c * b
  have hΔ_eq : Δ = L.det := (det_clm_p2 L).symm
  have hΔ_ne : Δ ≠ 0 := by rw [hΔ_eq]; exact hdet.ne'
  have hL_apply : ∀ u : P2, L u = (a * u.1 + b * u.2, c * u.1 + d * u.2) := by
    intro u
    have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  let invLin : P2 →ₗ[ℝ] P2 :=
    { toFun := fun v => ((d * v.1 - b * v.2) / Δ, (-c * v.1 + a * v.2) / Δ)
      map_add' := fun v w => by ext <;> dsimp <;> ring
      map_smul' := fun t v => by ext <;> dsimp <;> ring }
  let le : P2 ≃ₗ[ℝ] P2 := LinearEquiv.ofLinearMap L.toLinearMap invLin
    (by
      apply LinearMap.ext; intro v; ext
      · change (L (invLin v)).1 = v.1
        rw [hL_apply]; dsimp [invLin]; field_simp [hΔ_ne]; dsimp [Δ]; ring
      · change (L (invLin v)).2 = v.2
        rw [hL_apply]; dsimp [invLin]; field_simp [hΔ_ne]; dsimp [Δ]; ring)
    (by
      apply LinearMap.ext; intro u; ext
      · change (invLin (L u)).1 = u.1
        rw [hL_apply]; dsimp [invLin]; field_simp [hΔ_ne]; dsimp [Δ]; ring
      · change (invLin (L u)).2 = u.2
        rw [hL_apply]; dsimp [invLin]; field_simp [hΔ_ne]; dsimp [Δ]; ring)
  exact ⟨le.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

public lemma SmoothDiskDomain.isOpen_D (dom : SmoothDiskDomain) : IsOpen dom.D := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have huU : u ∈ dom.U := dom.disk_sub (unitDisk_subset_closed hu)
  have hsmooth : ContDiffAt ℝ 2 dom.Φ u := dom.Φ_smooth.contDiffAt (dom.U_open.mem_nhds huU)
  have hdet : 0 < (fderiv ℝ dom.Φ u).det := by
    rw [det_clm_p2]; exact dom.Φ_pos_jac u huU
  obtain ⟨e, he⟩ := clm_p2_toEquiv (fderiv ℝ dom.Φ u) hdet
  have hs : HasStrictFDerivAt dom.Φ (e : P2 →L[ℝ] P2) u := by
    rw [he]
    exact hsmooth.hasStrictFDerivAt
      (hsmooth.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have hmap := hs.map_nhds_eq_of_equiv
  have hmem : dom.Φ '' unitDisk ∈ 𝓝 (dom.Φ u) := by
    rw [← hmap]
    exact Filter.image_mem_map (isOpen_unitDisk.mem_nhds hu)
  exact hmem

public lemma SmoothDiskDomain.isBounded_D (dom : SmoothDiskDomain) : Bornology.IsBounded dom.D := by
  have hcomp : IsCompact (dom.Φ '' closedUnitDisk) :=
    isCompact_closedUnitDisk.image_of_continuousOn
      (dom.Φ_smooth.continuousOn.mono dom.disk_sub)
  exact hcomp.isBounded.subset (Set.image_mono unitDisk_subset_closed)

public lemma SmoothDiskDomain.isConnected_D (dom : SmoothDiskDomain) : IsConnected dom.D := by
  have hconn : IsConnected unitDisk := convex_unitDisk.isConnected ⟨(0, 0), by simp [unitDisk]⟩
  exact hconn.image dom.Φ
    (dom.Φ_smooth.continuousOn.mono (unitDisk_subset_closed.trans dom.disk_sub))

public lemma SmoothDiskDomain.hasDerivAt_γ (dom : SmoothDiskDomain) (t : ℝ) :
    HasDerivAt dom.γ (dom.tangent t) t := by
  have hmem : (Real.cos t, Real.sin t) ∈ dom.U :=
    dom.disk_sub (by
      change Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 1
      linarith [Real.cos_sq_add_sin_sq t])
  have hdiff : DifferentiableAt ℝ dom.Φ (Real.cos t, Real.sin t) :=
    (dom.Φ_smooth.contDiffAt (dom.U_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hcurve : HasDerivAt (fun s : ℝ => (Real.cos s, Real.sin s)) (-Real.sin t, Real.cos t) t :=
    (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hcurve

public lemma SmoothDiskDomain.γ_periodic (dom : SmoothDiskDomain) :
    dom.γ 0 = dom.γ (2 * Real.pi) := by
  simp [SmoothDiskDomain.γ]

public lemma SmoothDiskDomain.γ_mem_frontier (dom : SmoothDiskDomain) (t : ℝ) :
    dom.γ t ∈ frontier dom.D := by
  rw [frontier_eq_closure_inter_closure]
  let u : P2 := (Real.cos t, Real.sin t)
  have hu_norm : u.1 ^ 2 + u.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hu_closed : u ∈ closedUnitDisk := hu_norm.le
  have hu_U : u ∈ dom.U := dom.disk_sub hu_closed
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont : ContinuousAt dom.Φ u :=
      (dom.Φ_smooth.contDiffAt (dom.U_open.mem_nhds hu_U)).continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let s : ℝ := max (1 / 2) (1 - δ / 2)
    have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs_lt : s < 1 := max_lt (by norm_num) (by linarith)
    let v : P2 := (s * u.1, s * u.2)
    have hv_in : v ∈ unitDisk := by
      change (s * u.1) ^ 2 + (s * u.2) ^ 2 < 1
      have : (s * u.1) ^ 2 + (s * u.2) ^ 2 = s ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      rw [this, hu_norm, mul_one]
      nlinarith
    have hv_dist : dist v u < δ := by
      have h1 : |s - 1| = 1 - s := by rw [abs_of_neg (by linarith)]; ring
      have h2 : 1 - s ≤ δ / 2 := by linarith [le_max_right (1 / 2) (1 - δ / 2)]
      have h3 : |u.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.2, hu_norm]
      have h4 : |u.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1, hu_norm]
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, show v.1 - u.1 = (s - 1) * u.1 by dsimp [v]; ring, abs_mul, h1]
        nlinarith [abs_nonneg u.1]
      · rw [Real.dist_eq, show v.2 - u.2 = (s - 1) * u.2 by dsimp [v]; ring, abs_mul, h1]
        nlinarith [abs_nonneg u.2]
    refine ⟨dom.Φ v, ⟨v, hv_in, rfl⟩, ?_⟩
    rw [dist_comm]
    exact hδ hv_dist
  · rw [show dom.Dᶜ = dom.Dᶜ from rfl]
    refine subset_closure ?_
    rintro ⟨v, hv_in, hveq⟩
    have hv_U : v ∈ dom.U := dom.disk_sub (unitDisk_subset_closed hv_in)
    have heq : v = u := dom.Φ_inj hv_U hu_U hveq
    rw [heq] at hv_in
    have : u.1 ^ 2 + u.2 ^ 2 < 1 := hv_in
    linarith

private lemma polar_hasFDerivAt (p : P2) :
    HasFDerivAt (fun q : P2 => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (((Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : P2 => q.1 * Real.cos q.2)
      ((Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have hb := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    convert ha.mul hb using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro v
      simp; ring
  have h2 : HasFDerivAt (fun q : P2 => q.1 * Real.sin q.2)
      ((Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have hb := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    convert ha.mul hb using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro v
      simp; ring
  exact h1.prodMk h2

private lemma polar_det_eq (p : P2) :
    (fderiv ℝ (fun q : P2 => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) p).det = p.1 := by
  rw [(polar_hasFDerivAt p).fderiv, det_clm_p2]
  simp only [ContinuousLinearMap.prod_apply, sub_apply,
    add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
  calc Real.cos p.2 * (p.1 * Real.cos p.2) - Real.sin p.2 * -(p.1 * Real.sin p.2)
      = p.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = p.1 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma polar_injOn :
    Set.InjOn (fun q : P2 => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Ioo 0 1 ×ˢ Ioo 0 (2 * Real.pi)) := by
  rintro ⟨r1, t1⟩ ⟨⟨hr1, _⟩, ht1l, ht1u⟩ ⟨r2, t2⟩ ⟨⟨hr2, _⟩, ht2l, ht2u⟩ heq
  dsimp only at hr1 ht1l ht1u hr2 ht2l ht2u
  have h1 : r1 * Real.cos t1 = r2 * Real.cos t2 := congrArg Prod.fst heq
  have h2 : r1 * Real.sin t1 = r2 * Real.sin t2 := congrArg Prod.snd heq
  have hr_eq : r1 = r2 := by
    have hsq : r1 ^ 2 = r2 ^ 2 := by
      have s1 := Real.cos_sq_add_sin_sq t1
      have s2 := Real.cos_sq_add_sin_sq t2
      nlinarith [congrArg (· ^ 2) h1, congrArg (· ^ 2) h2]
    nlinarith
  subst hr_eq
  have hc : Real.cos t1 = Real.cos t2 := mul_left_cancel₀ hr1.ne' h1
  have hs : Real.sin t1 = Real.sin t2 := mul_left_cancel₀ hr1.ne' h2
  have ht_eq : t1 = t2 := by
    by_cases hle1 : t1 ≤ Real.pi <;> by_cases hle2 : t2 ≤ Real.pi
    · have := congrArg Real.arccos hc
      rwa [Real.arccos_cos ht1l.le hle1, Real.arccos_cos ht2l.le hle2] at this
    · have hpos1 : 0 ≤ Real.sin t1 := Real.sin_nonneg_of_nonneg_of_le_pi ht1l.le hle1
      have hneg2 : Real.sin t2 < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := t2 - 2 * Real.pi)
          (by linarith) (by linarith)
        simpa [Real.sin_sub_two_pi] using h
      linarith
    · have hneg1 : Real.sin t1 < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := t1 - 2 * Real.pi)
          (by linarith) (by linarith)
        simpa [Real.sin_sub_two_pi] using h
      have hpos2 : 0 ≤ Real.sin t2 := Real.sin_nonneg_of_nonneg_of_le_pi ht2l.le hle2
      linarith
    · have hc' : Real.cos (2 * Real.pi - t1) = Real.cos (2 * Real.pi - t2) := by
        simpa [Real.cos_two_pi_sub] using hc
      have := congrArg Real.arccos hc'
      rw [Real.arccos_cos (by linarith) (by linarith),
          Real.arccos_cos (by linarith) (by linarith)] at this
      linarith
  exact Prod.ext rfl ht_eq

private lemma polar_image_eq :
    (fun q : P2 => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) ''
        (Ioo 0 1 ×ˢ Ioo 0 (2 * Real.pi)) =
      unitDisk \ {u : P2 | u.2 = 0 ∧ 0 ≤ u.1} := by
  ext u
  constructor
  · rintro ⟨⟨r, t⟩, ⟨⟨hr0, hr1⟩, ht0, htu⟩, rfl⟩
    dsimp only at hr0 hr1 ht0 htu
    refine ⟨?_, ?_⟩
    · change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 < 1
      have : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
        calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
            = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [this]; nlinarith
    · rintro ⟨hzero, hnonneg⟩
      have hsin : Real.sin t = 0 := (mul_eq_zero.mp hzero).resolve_left hr0.ne'
      have hcos : 0 ≤ Real.cos t := nonneg_of_mul_nonneg_right hnonneg hr0
      by_cases hlt : t < Real.pi
      · linarith [Real.sin_pos_of_pos_of_lt_pi ht0 hlt]
      · by_cases heq : t = Real.pi
        · subst heq; simp at hcos; linarith
        · have hgt : Real.pi < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have : Real.sin t < 0 := by
            have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * Real.pi)
              (by linarith) (by linarith)
            simpa [Real.sin_sub_two_pi] using this
          linarith
  · intro ⟨hu, hnot⟩
    let r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
    have hpos_sq : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra hle
      have h0 : u.1 = 0 ∧ u.2 = 0 := ⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.1]⟩
      exact hnot ⟨h0.2, h0.1.ge⟩
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_sq
    have hr_lt : r < 1 := by
      have hsq : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hpos_sq.le
      have hu' : u.1 ^ 2 + u.2 ^ 2 < 1 := hu
      nlinarith
    by_cases hy : u.2 = 0
    · have hxneg : u.1 < 0 := lt_of_not_ge fun h => hnot ⟨hy, h⟩
      refine ⟨(r, Real.pi), ⟨⟨hr_pos, hr_lt⟩, Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
      ext
      · dsimp; rw [Real.cos_pi, mul_neg_one]
        have hsr : r ^ 2 = u.1 ^ 2 := by
          dsimp only [r]; rw [Real.sq_sqrt hpos_sq.le, hy]; ring
        nlinarith
      · simp [hy]
    · have hx_bd : -1 < u.1 / r ∧ u.1 / r < 1 := by
        have hsq : u.1 ^ 2 < r ^ 2 := by
          have := Real.sq_sqrt hpos_sq.le
          have : 0 < u.2 ^ 2 := sq_pos_of_ne_zero hy
          linarith
        exact ⟨(lt_div_iff₀ hr_pos).mpr (by nlinarith), (div_lt_iff₀ hr_pos).mpr (by nlinarith)⟩
      let θ := if 0 < u.2 then Real.arccos (u.1 / r) else 2 * Real.pi - Real.arccos (u.1 / r)
      have hθ_in : θ ∈ Ioo 0 (2 * Real.pi) := by
        have ha0 : 0 < Real.arccos (u.1 / r) := Real.arccos_pos.mpr hx_bd.2
        have haπ : Real.arccos (u.1 / r) < Real.pi := Real.arccos_lt_pi.mpr hx_bd.1
        by_cases hypos : 0 < u.2
        · simp only [θ, ite_eq_left hypos]; exact ⟨ha0, by linarith⟩
        · simp only [θ, ite_eq_right hypos]; exact ⟨by linarith, by linarith⟩
      have hcosθ : r * Real.cos θ = u.1 := by
        by_cases hypos : 0 < u.2
        · simp [θ, hypos, Real.cos_arccos hx_bd.1.le hx_bd.2.le, mul_div_cancel₀ _ hr_pos.ne']
        · simp [θ, hypos, Real.cos_two_pi_sub, Real.cos_arccos hx_bd.1.le hx_bd.2.le,
            mul_div_cancel₀ _ hr_pos.ne']
      have hsinθ : r * Real.sin θ = u.2 := by
        have hsin_a : r * Real.sin (Real.arccos (u.1 / r)) = |u.2| := by
          rw [Real.sin_arccos]
          have h1 : 1 - (u.1 / r) ^ 2 = u.2 ^ 2 / r ^ 2 := by
            have hsr : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hpos_sq.le
            field_simp [hr_pos.ne']; linarith
          rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le,
            mul_div_cancel₀ _ hr_pos.ne']
        by_cases hypos : 0 < u.2
        · simp only [θ, ite_eq_left hypos]; rw [hsin_a, abs_of_pos hypos]
        · simp only [θ, ite_eq_right hypos, Real.sin_two_pi_sub, mul_neg]
          rw [hsin_a, abs_of_neg (lt_of_le_of_ne (not_lt.mp hypos) hy), neg_neg]
      exact ⟨(r, θ), ⟨⟨hr_pos, hr_lt⟩, hθ_in⟩, Prod.ext hcosθ hsinθ⟩

/-- **二维光滑圆盘同胚区域上的 Green 公式**（无条件证明）。 -/
public theorem green_theorem_smoothDiskDomain (dom : SmoothDiskDomain)
    {P Q : P2 → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), dot2 (vectorField2 P Q (dom.γ t)) (dom.tangent t) =
      ∫ p in dom.D, (partialX Q p - partialY P p) := by
  let polar : P2 → P2 := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  let ψ : P2 → P2 := dom.Φ ∘ polar
  let rect : Set P2 := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hpolar_smooth : ContDiff ℝ 2 polar := by
    change ContDiff ℝ 2 fun q : P2 => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    fun_prop
  have hpolar_mem : ∀ q ∈ rect, polar q ∈ closedUnitDisk := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, _⟩
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1
    have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [this]; nlinarith
  have hψ_smooth_at : ∀ q ∈ rect, ContDiffAt ℝ 2 ψ q := fun q hq =>
    (dom.Φ_smooth.contDiffAt (dom.U_open.mem_nhds (dom.disk_sub (hpolar_mem q hq)))).comp q
      hpolar_smooth.contDiffAt
  have hψ_r_eq : ∀ q ∈ rect, fderiv ℝ ψ q (1, 0) =
      fderiv ℝ dom.Φ (polar q) (Real.cos q.2, Real.sin q.2) := by
    intro q hq
    have hΦd := (dom.Φ_smooth.contDiffAt
      (dom.U_open.mem_nhds (dom.disk_sub (hpolar_mem q hq)))).differentiableAt (by norm_num)
    have hcomp := (hΦd.hasFDerivAt.comp q (polar_hasFDerivAt q)).fderiv
    change fderiv ℝ (dom.Φ ∘ polar) q (1, 0) = _
    rw [hcomp]
    simp [ContinuousLinearMap.comp_apply]
  have hψ_θ_eq : ∀ q ∈ rect, fderiv ℝ ψ q (0, 1) =
      fderiv ℝ dom.Φ (polar q) (-q.1 * Real.sin q.2, q.1 * Real.cos q.2) := by
    intro q hq
    have hΦd := (dom.Φ_smooth.contDiffAt
      (dom.U_open.mem_nhds (dom.disk_sub (hpolar_mem q hq)))).differentiableAt (by norm_num)
    have hcomp := (hΦd.hasFDerivAt.comp q (polar_hasFDerivAt q)).fderiv
    change fderiv ℝ (dom.Φ ∘ polar) q (0, 1) = _
    rw [hcomp]
    simp [ContinuousLinearMap.comp_apply]
  let A : P2 → ℝ := fun q => dot2 (vectorField2 P Q (ψ q)) (fderiv ℝ ψ q (1, 0))
  let B : P2 → ℝ := fun q => dot2 (vectorField2 P Q (ψ q)) (fderiv ℝ ψ q (0, 1))
  let G : P2 → ℝ := fun q => (partialX Q (ψ q) - partialY P (ψ q)) * (jac2 dom.Φ (polar q) * q.1)
  have hjac_ψ : ∀ q ∈ rect,
      (fderiv ℝ ψ q (1, 0)).1 * (fderiv ℝ ψ q (0, 1)).2 -
        (fderiv ℝ ψ q (1, 0)).2 * (fderiv ℝ ψ q (0, 1)).1 = jac2 dom.Φ (polar q) * q.1 := by
    intro q hq
    rw [hψ_r_eq q hq, hψ_θ_eq q hq]
    let L := fderiv ℝ dom.Φ (polar q)
    have hL : ∀ v : P2, L v = (v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1,
        v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2) := by
      intro v
      have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      ext <;> simp
    change (L (Real.cos q.2, Real.sin q.2)).1 * (L (-q.1 * Real.sin q.2, q.1 * Real.cos q.2)).2 -
      (L (Real.cos q.2, Real.sin q.2)).2 * (L (-q.1 * Real.sin q.2, q.1 * Real.cos q.2)).1 =
      ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) * q.1
    rw [hL (Real.cos q.2, Real.sin q.2), hL (-q.1 * Real.sin q.2, q.1 * Real.cos q.2)]
    dsimp only
    calc (Real.cos q.2 * (L (1, 0)).1 + Real.sin q.2 * (L (0, 1)).1) *
            (-q.1 * Real.sin q.2 * (L (1, 0)).2 + q.1 * Real.cos q.2 * (L (0, 1)).2) -
          (Real.cos q.2 * (L (1, 0)).2 + Real.sin q.2 * (L (0, 1)).2) *
            (-q.1 * Real.sin q.2 * (L (1, 0)).1 + q.1 * Real.cos q.2 * (L (0, 1)).1)
        = ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) * q.1 *
            (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) * q.1 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  have hderiv_diff : ∀ q ∈ rect,
      HasDerivAt (fun r => B (r, q.2)) (fderiv ℝ B q (1, 0)) q.1 ∧
      HasDerivAt (fun θ => A (q.1, θ)) (fderiv ℝ A q (0, 1)) q.2 ∧
      fderiv ℝ B q (1, 0) - fderiv ℝ A q (0, 1) = G q := by
    intro q hq
    have hψ2 := hψ_smooth_at q hq
    have hψ_d : DifferentiableAt ℝ ψ q := hψ2.differentiableAt (by norm_num)
    have hdψ_d : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
      (hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hψr_d : HasFDerivAt (fun p => fderiv ℝ ψ p (1, 0))
        ((ContinuousLinearMap.apply ℝ P2 (1, 0)).comp (fderiv ℝ (fderiv ℝ ψ) q)) q :=
      ((ContinuousLinearMap.apply ℝ P2 (1, 0) : (P2 →L[ℝ] P2) →L[ℝ] P2).hasFDerivAt).comp
        q hdψ_d.hasFDerivAt
    have hψθ_d : HasFDerivAt (fun p => fderiv ℝ ψ p (0, 1))
        ((ContinuousLinearMap.apply ℝ P2 (0, 1)).comp (fderiv ℝ (fderiv ℝ ψ) q)) q :=
      ((ContinuousLinearMap.apply ℝ P2 (0, 1) : (P2 →L[ℝ] P2) →L[ℝ] P2).hasFDerivAt).comp
        q hdψ_d.hasFDerivAt
    have hsymm : (fderiv ℝ (fderiv ℝ ψ) q (1, 0)) (0, 1) =
        (fderiv ℝ (fderiv ℝ ψ) q (0, 1)) (1, 0) :=
      (hψ2.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
    have hPψ_d : HasFDerivAt (P ∘ ψ) ((fderiv ℝ P (ψ q)).comp (fderiv ℝ ψ q)) q :=
      (hP.differentiable (by norm_num) (ψ q)).hasFDerivAt.comp q hψ_d.hasFDerivAt
    have hQψ_d : HasFDerivAt (Q ∘ ψ) ((fderiv ℝ Q (ψ q)).comp (fderiv ℝ ψ q)) q :=
      (hQ.differentiable (by norm_num) (ψ q)).hasFDerivAt.comp q hψ_d.hasFDerivAt
    have hA_d : HasFDerivAt A _ q :=
      (hPψ_d.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hψr_d)).add
        (hQψ_d.mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hψr_d))
    have hB_d : HasFDerivAt B _ q :=
      (hPψ_d.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hψθ_d)).add
        (hQψ_d.mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hψθ_d))
    refine ⟨?_, ?_, ?_⟩
    · rw [hB_d.fderiv]
      exact hB_d.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    · rw [hA_d.fderiv]
      exact hA_d.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    · rw [hB_d.fderiv, hA_d.fderiv]
      have hdP : ∀ v : P2, fderiv ℝ P (ψ q) v =
          partialX P (ψ q) * v.1 + partialY P (ψ q) * v.2 := by
        intro v
        have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
        simp only [smul_eq_mul, partialX, partialY]; ring
      have hdQ : ∀ v : P2, fderiv ℝ Q (ψ q) v =
          partialX Q (ψ q) * v.1 + partialY Q (ψ q) * v.2 := by
        intro v
        have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
        simp only [smul_eq_mul, partialX, partialY]; ring
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Function.comp_apply, smul_eq_mul]
      rw [hdP, hdP, hdQ, hdQ, hsymm]
      dsimp only [G]
      rw [← hjac_ψ q hq]
      ring
  have hG_cont : ContinuousOn G rect := by
    have hψ_c : ContinuousOn ψ rect :=
      (dom.Φ_smooth.continuousOn.mono dom.disk_sub).comp hpolar_smooth.continuous.continuousOn
        hpolar_mem
    have hPx : ContinuousOn (fun q => partialX P (ψ q)) rect :=
      ((hP.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)).continuousOn.comp hψ_c (fun _ _ => Set.mem_univ _)
    have hPy : ContinuousOn (fun q => partialY P (ψ q)) rect :=
      ((hP.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)).continuousOn.comp hψ_c (fun _ _ => Set.mem_univ _)
    have hQx : ContinuousOn (fun q => partialX Q (ψ q)) rect :=
      ((hQ.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)).continuousOn.comp hψ_c (fun _ _ => Set.mem_univ _)
    have hfd : ContinuousOn (fun q => fderiv ℝ dom.Φ (polar q)) rect :=
      (dom.Φ_smooth.continuousOn_fderiv_of_isOpen dom.U_open (by norm_num)).comp
        hpolar_smooth.continuous.continuousOn (fun q hq => dom.disk_sub (hpolar_mem q hq))
    have hjac_c : ContinuousOn (fun q => jac2 dom.Φ (polar q)) rect := by
      unfold jac2
      exact (((ContinuousLinearMap.apply ℝ P2 (1, 0)).continuous.fst.comp_continuousOn hfd).mul
        ((ContinuousLinearMap.apply ℝ P2 (0, 1)).continuous.snd.comp_continuousOn hfd)).sub
        (((ContinuousLinearMap.apply ℝ P2 (1, 0)).continuous.snd.comp_continuousOn hfd).mul
        ((ContinuousLinearMap.apply ℝ P2 (0, 1)).continuous.fst.comp_continuousOn hfd))
    exact (hQx.sub hPy).mul (hjac_c.mul continuousOn_fst)
  -- Iterated integral of G equals boundary integral
  have hiter : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, G (r, θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), dot2 (vectorField2 P Q (dom.γ θ)) (dom.tangent θ) := by
    have hBr_cont : ContinuousOn (fun q => fderiv ℝ B q (1, 0)) rect := by
      have : ContinuousOn (fun q => fderiv ℝ B q (1, 0)) rect := by
        -- Use continuity of d(P∘ψ), d(Q∘ψ), ψ_θ, ψ_{rθ}
        have hψ2_on : ContDiffOn ℝ 2 ψ (polar ⁻¹' dom.U) :=
          dom.Φ_smooth.comp hpolar_smooth.contDiffOn (fun _ h => h)
        have hopen : IsOpen (polar ⁻¹' dom.U) := dom.U_open.preimage hpolar_smooth.continuous
        have hsub : rect ⊆ polar ⁻¹' dom.U := fun q hq => dom.disk_sub (hpolar_mem q hq)
        have hB_c1 : ContDiffOn ℝ 1 B (polar ⁻¹' dom.U) := by
          have hψ_c1 : ContDiffOn ℝ 1 ψ (polar ⁻¹' dom.U) := hψ2_on.of_le (by norm_num)
          have hψθ_c1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ ψ q (0, 1)) (polar ⁻¹' dom.U) :=
            (ContinuousLinearMap.apply ℝ P2 (0, 1)).contDiff.comp_contDiffOn
              (hψ2_on.fderiv_of_isOpen hopen (by norm_num))
          exact ((hP.comp_contDiffOn hψ_c1).mul hψθ_c1.fst).add
            ((hQ.comp_contDiffOn hψ_c1).mul hψθ_c1.snd)
        exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
          (hB_c1.continuousOn_fderiv_of_isOpen hopen (by norm_num))).mono hsub
      exact this
    have hAθ_cont : ContinuousOn (fun q => fderiv ℝ A q (0, 1)) rect := by
      have hψ2_on : ContDiffOn ℝ 2 ψ (polar ⁻¹' dom.U) :=
        dom.Φ_smooth.comp hpolar_smooth.contDiffOn (fun _ h => h)
      have hopen : IsOpen (polar ⁻¹' dom.U) := dom.U_open.preimage hpolar_smooth.continuous
      have hsub : rect ⊆ polar ⁻¹' dom.U := fun q hq => dom.disk_sub (hpolar_mem q hq)
      have hA_c1 : ContDiffOn ℝ 1 A (polar ⁻¹' dom.U) := by
        have hψ_c1 : ContDiffOn ℝ 1 ψ (polar ⁻¹' dom.U) := hψ2_on.of_le (by norm_num)
        have hψr_c1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ ψ q (1, 0)) (polar ⁻¹' dom.U) :=
          (ContinuousLinearMap.apply ℝ P2 (1, 0)).contDiff.comp_contDiffOn
            (hψ2_on.fderiv_of_isOpen hopen (by norm_num))
        exact ((hP.comp_contDiffOn hψ_c1).mul hψr_c1.fst).add
          ((hQ.comp_contDiffOn hψ_c1).mul hψr_c1.snd)
      exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn
        (hA_c1.continuousOn_fderiv_of_isOpen hopen (by norm_num))).mono hsub
    have hsplit : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ r in (0 : ℝ)..1, G (r, θ) =
          (∫ r in (0 : ℝ)..1, fderiv ℝ B (r, θ) (1, 0)) -
          (∫ r in (0 : ℝ)..1, fderiv ℝ A (r, θ) (0, 1)) := by
      intro θ hθ
      have h1 : IntervalIntegrable (fun r => fderiv ℝ B (r, θ) (1, 0)) volume 0 1 :=
        (hBr_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨hr, hθ⟩).intervalIntegrable_of_Icc (by norm_num)
      have h2 : IntervalIntegrable (fun r => fderiv ℝ A (r, θ) (0, 1)) volume 0 1 :=
        (hAθ_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨hr, hθ⟩).intervalIntegrable_of_Icc (by norm_num)
      rw [← intervalIntegral.integral_sub h1 h2]
      exact intervalIntegral.integral_congr fun r hr =>
        ((hderiv_diff (r, θ) ⟨by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr,
          hθ⟩).2.2).symm
    rw [intervalIntegral.integral_congr fun θ hθ =>
      hsplit θ (by simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ)]
    have hB_eq : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ r in (0 : ℝ)..1, fderiv ℝ B (r, θ) (1, 0) = B (1, θ) - B (0, θ) := by
      intro θ hθ
      have hInt : IntervalIntegrable (fun r => fderiv ℝ B (r, θ) (1, 0)) volume 0 1 :=
        (hBr_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨hr, hθ⟩).intervalIntegrable_of_Icc (by norm_num)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => by
          simpa only [] using (hderiv_diff (r, θ)
            ⟨by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr, hθ⟩).1)
        hInt
    have hB1 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        B (1, θ) = dot2 (vectorField2 P Q (dom.γ θ)) (dom.tangent θ) := fun θ hθ => by
      dsimp [B, ψ, polar, SmoothDiskDomain.γ, SmoothDiskDomain.tangent]
      rw [hψ_θ_eq (1, θ) ⟨by norm_num, hθ⟩]
      simp [polar]
    have hB0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), B (0, θ) = 0 := fun θ hθ => by
      dsimp [B]
      rw [hψ_θ_eq (0, θ) ⟨by norm_num, hθ⟩]
      have hz : (-(0 : ℝ) * Real.sin θ, (0 : ℝ) * Real.cos θ) = (0 : P2) := by ext <;> simp
      rw [hz, map_zero]
      simp [dot2]
    have hBint : IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..1, fderiv ℝ B (r, θ) (1, 0))
        volume 0 (2 * Real.pi) := by
      have hcont_rhs : ContinuousOn (fun θ => dot2 (vectorField2 P Q (dom.γ θ)) (dom.tangent θ))
          (Set.Icc 0 (2 * Real.pi)) := by
        have hγ_c : Continuous dom.γ :=
          continuous_iff_continuousAt.mpr fun t => (dom.hasDerivAt_γ t).continuousAt
        have hfd_c : Continuous (fun θ => fderiv ℝ dom.Φ (Real.cos θ, Real.sin θ)) :=
          (dom.Φ_smooth.continuousOn_fderiv_of_isOpen dom.U_open (by norm_num)).comp_continuous
            (by fun_prop : Continuous fun s : ℝ => (Real.cos s, Real.sin s))
            fun θ => dom.disk_sub (by
              change Real.cos θ ^ 2 + Real.sin θ ^ 2 ≤ 1
              linarith [Real.cos_sq_add_sin_sq θ])
        have ht_c : Continuous dom.tangent := by
          unfold SmoothDiskDomain.tangent
          exact (hfd_c.clm_apply (by fun_prop : Continuous fun θ : ℝ => (-Real.sin θ, Real.cos θ)))
        exact ((hP.continuous.comp hγ_c).mul ht_c.fst |>.add
          ((hQ.continuous.comp hγ_c).mul ht_c.snd)).continuousOn
      exact (hcont_rhs.congr fun θ hθ => by
        rw [hB_eq θ hθ, hB1 θ hθ, hB0 θ hθ, sub_zero]).intervalIntegrable_of_Icc (by positivity)
    have hAint : IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..1, fderiv ℝ A (r, θ) (0, 1))
        volume 0 (2 * Real.pi) := by
      have hA_on : IntegrableOn (fun q : P2 => fderiv ℝ A q (0, 1))
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (hAθ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hprod_int : Integrable (fun q : P2 => fderiv ℝ A q (0, 1))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod
            (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
        rwa [Measure.prod_restrict]
      have h : IntegrableOn (fun θ => ∫ r in Ioc (0 : ℝ) 1, fderiv ℝ A (r, θ) (0, 1))
          (Ioc (0 : ℝ) (2 * Real.pi)) volume := hprod_int.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact h.congr_fun (fun θ _ => by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]) measurableSet_Ioc
    rw [intervalIntegral.integral_sub hBint hAint]
    have hB_val : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1, fderiv ℝ B (r, θ) (1, 0) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), dot2 (vectorField2 P Q (dom.γ θ)) (dom.tangent θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ
      rw [hB_eq θ hθ', hB1 θ hθ', hB0 θ hθ', sub_zero]
    have hA_val : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1, fderiv ℝ A (r, θ) (0, 1) = 0 := by
      have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in (0 : ℝ)..1, fderiv ℝ A (r, θ) (0, 1) =
          ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ A (r, θ) (0, 1) := by
        have hA_on : IntegrableOn (fun q : P2 => fderiv ℝ A q (0, 1))
            (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) volume :=
          (hAθ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        have hprod_int : Integrable (fun q : P2 => fderiv ℝ A q (0, 1))
            ((volume.restrict (Ioc (0 : ℝ) 1)).prod
              (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
          rwa [Measure.prod_restrict]
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact (MeasureTheory.integral_integral_swap hprod_int).symm
      rw [hswap]
      have hzero : ∀ r ∈ Set.Icc (0 : ℝ) 1,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ A (r, θ) (0, 1) = 0 := by
        intro r hr
        have hInt : IntervalIntegrable (fun θ => fderiv ℝ A (r, θ) (0, 1)) volume 0 (2 * Real.pi) :=
          (hAθ_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun θ hθ => ⟨hr, hθ⟩).intervalIntegrable_of_Icc (by positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ hθ => by
            simpa only [] using (hderiv_diff (r, θ)
              ⟨hr, by simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ⟩).2.1)
          hInt]
        have h2pi : A (r, 2 * Real.pi) = A (r, 0) := by
          dsimp [A, ψ, polar]
          rw [hψ_r_eq (r, 2 * Real.pi) ⟨hr, by positivity, le_rfl⟩,
              hψ_r_eq (r, 0) ⟨hr, le_rfl, by positivity⟩]
          simp [polar]
        linarith
      rw [intervalIntegral.integral_congr fun r hr =>
        hzero r (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr)]
      simp
    rw [hB_val, hA_val, sub_zero]
  rw [← hiter]
  -- Two-step change of variables from (0, 1) × (0, 2π) to unitDisk to dom.D
  let box := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, G (r, θ) = ∫ q in box, G q := by
    have hG_on : IntegrableOn G (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hprod_int : Integrable G
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rwa [Measure.prod_restrict]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [← MeasureTheory.integral_integral_swap hprod_int,
      ← MeasureTheory.integral_prod G hprod_int, Measure.prod_restrict]
    refine setIntegral_congr_set ?_
    have hdiff_null : (volume : Measure P2)
        ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) \ box) = 0 := by
      have hsub : (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) \ box ⊆
          (({1} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({2 * Real.pi} : Set ℝ)) := by
        rintro ⟨r, θ⟩ ⟨⟨⟨hr0, hr1⟩, ⟨hθ0, hθ1⟩⟩, hnb⟩
        by_cases hre : r = 1
        · exact Or.inl ⟨hre, trivial⟩
        · have hθe : θ = 2 * Real.pi := by
            by_contra hne
            exact hnb ⟨⟨hr0, lt_of_le_of_ne hr1 hre⟩, ⟨hθ0, lt_of_le_of_ne hθ1 hne⟩⟩
          exact Or.inr ⟨trivial, hθe⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hbox_sub : box ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi) :=
      Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
    exact (sdiff_null_ae_eq_self hdiff_null).symm.trans (by
      rw [show (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) \
          ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) \ box) = box by
        ext x; constructor
        · intro ⟨hx, hn⟩; by_contra hnb; exact hn ⟨hx, hnb⟩
        · intro hx; exact ⟨hbox_sub hx, fun h => h.2 hx⟩])
  rw [h1]
  have : (volume : Measure P2).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hcov2 : ∫ p in dom.D, (partialX Q p - partialY P p) =
      ∫ u in unitDisk, (partialX Q (dom.Φ u) - partialY P (dom.Φ u)) * jac2 dom.Φ u := by
    have hc := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_unitDisk.measurableSet (f := dom.Φ) (f' := fderiv ℝ dom.Φ)
      (fun u hu => ((dom.Φ_smooth.contDiffAt
        (dom.U_open.mem_nhds (dom.disk_sub (unitDisk_subset_closed hu)))).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (dom.Φ_inj.mono (unitDisk_subset_closed.trans dom.disk_sub))
      (fun p => partialX Q p - partialY P p)
    rw [SmoothDiskDomain.D, hc]
    refine setIntegral_congr_fun isOpen_unitDisk.measurableSet fun u hu => ?_
    rw [det_clm_p2]
    change |jac2 dom.Φ u| • (partialX Q (dom.Φ u) - partialY P (dom.Φ u)) = _
    rw [abs_of_pos (dom.Φ_pos_jac u (dom.disk_sub (unitDisk_subset_closed hu))),
      smul_eq_mul, mul_comm]
  rw [hcov2]
  have hnull_ray : (volume : Measure P2) {u : P2 | u.2 = 0} = 0 := by
    have hset : {u : P2 | u.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext u; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae_disk : (unitDisk \ {u : P2 | u.2 = 0 ∧ 0 ≤ u.1} : Set P2) =ᵐ[volume] unitDisk :=
    sdiff_null_ae_eq_self (measure_mono_null (fun _ h => h.1) hnull_ray)
  rw [← setIntegral_congr_set hae_disk, ← polar_image_eq]
  have hcov1 := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo) (f := polar) (f' := fderiv ℝ polar)
    (fun q _ => by
      have hd := polar_hasFDerivAt q
      rw [hd.fderiv]; exact hd.hasFDerivWithinAt)
    polar_injOn
    (fun u => (partialX Q (dom.Φ u) - partialY P (dom.Φ u)) * jac2 dom.Φ u)
  rw [hcov1]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq => ?_
  rw [polar_det_eq, abs_of_pos hq.1.1, smul_eq_mul]
  dsimp only [G, ψ, Function.comp_apply]
  ring

/-! ### Part 2: 3D 拓扑、行列式与 Gauss 散度定理 -/

private lemma unitBall3_subset_closed : unitBall3 ⊆ closedUnitBall3 :=
  fun _ (hu : _ < 1) => show _ ≤ 1 from le_of_lt hu

private lemma isOpen_unitBall3 : IsOpen unitBall3 :=
  isOpen_lt
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
      ((continuous_apply 2).pow 2))
    continuous_const

private lemma isClosed_closedUnitBall3 : IsClosed closedUnitBall3 :=
  isClosed_le
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
      ((continuous_apply 2).pow 2))
    continuous_const

private lemma isCompact_closedUnitBall3 : IsCompact closedUnitBall3 := by
  have hsub : closedUnitBall3 ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
    intro u hu i _
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≤ 1 := hu
    have hi : (u i) ^ 2 ≤ 1 := by
      fin_cases i
      · change (u 0) ^ 2 ≤ 1; linarith [sq_nonneg (u 1), sq_nonneg (u 2), hsq]
      · change (u 1) ^ 2 ≤ 1; linarith [sq_nonneg (u 0), sq_nonneg (u 2), hsq]
      · change (u 2) ^ 2 ≤ 1; linarith [sq_nonneg (u 0), sq_nonneg (u 1), hsq]
    exact ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closedUnitBall3 hsub

private lemma convex_unitBall3 : Convex ℝ unitBall3 := by
  intro x hx y hy a b ha hb hab
  change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 + (a * x 2 + b * y 2) ^ 2 < 1
  have hsq : ∀ i : Fin 3, (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := fun i => by
    have : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
    nlinarith
  have hlt : a * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) +
      b * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) < a + b := by
    have hx' : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < 1 := hx
    have hy' : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 < 1 := hy
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  linarith [hsq 0, hsq 1, hsq 2]

private lemma det_clm_p3 (L : Point3 →L[ℝ] Point3) :
    L.det = dot3 (L (basisVec 0)) (cross3 (L (basisVec 1)) (L (basisVec 2))) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, basisVec, dot3, cross3]
  ring

private lemma clm_p3_toEquiv (L : Point3 →L[ℝ] Point3) (hdet : 0 < L.det) :
    ∃ e : Point3 ≃L[ℝ] Point3, (e : Point3 →L[ℝ] Point3) = L := by
  let c0 := L (basisVec 0)
  let c1 := L (basisVec 1)
  let c2 := L (basisVec 2)
  let Δ := dot3 c0 (cross3 c1 c2)
  have hΔ_eq : Δ = L.det := (det_clm_p3 L).symm
  have hΔ_ne : Δ ≠ 0 := by rw [hΔ_eq]; exact hdet.ne'
  have hL_apply : ∀ u : Point3, L u = u 0 • c0 + u 1 • c1 + u 2 • c2 := by
    intro u
    have hu : u = u 0 • basisVec 0 + u 1 • basisVec 1 + u 2 • basisVec 2 := by
      ext i; fin_cases i <;> simp [basisVec]
    conv_lhs => rw [hu]
    simp [c0, c1, c2, map_add, map_smul]
  let invLin : Point3 →ₗ[ℝ] Point3 :=
    { toFun := fun v =>
        ![dot3 v (cross3 c1 c2) / Δ, dot3 v (cross3 c2 c0) / Δ, dot3 v (cross3 c0 c1) / Δ]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [dot3] <;> ring
      map_smul' := fun t v => by ext i; fin_cases i <;> simp [dot3] <;> ring }
  let le : Point3 ≃ₗ[ℝ] Point3 := LinearEquiv.ofLinearMap L.toLinearMap invLin
    (by
      apply LinearMap.ext; intro v
      change L (invLin v) = v
      rw [hL_apply]
      ext i
      fin_cases i <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, invLin, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          dot3, cross3] <;>
        field_simp [hΔ_ne] <;> dsimp [Δ, dot3, cross3] <;> ring)
    (by
      apply LinearMap.ext; intro u
      change invLin (L u) = u
      rw [hL_apply]
      ext i
      fin_cases i
      · change dot3 (u 0 • c0 + u 1 • c1 + u 2 • c2) (cross3 c1 c2) / Δ = u 0
        rw [div_eq_iff hΔ_ne]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ, dot3, cross3]
        ring
      · change dot3 (u 0 • c0 + u 1 • c1 + u 2 • c2) (cross3 c2 c0) / Δ = u 1
        rw [div_eq_iff hΔ_ne]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ, dot3, cross3]
        ring
      · change dot3 (u 0 • c0 + u 1 • c1 + u 2 • c2) (cross3 c0 c1) / Δ = u 2
        rw [div_eq_iff hΔ_ne]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ, dot3, cross3]
        ring)
  refine ⟨le.toContinuousLinearEquiv, ?_⟩
  ext u
  rfl

public lemma SmoothBallDomain.isOpen_Ω (dom : SmoothBallDomain) : IsOpen dom.Ω := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have huU : u ∈ dom.U := dom.ball_sub (unitBall3_subset_closed hu)
  have hsmooth : ContDiffAt ℝ 2 dom.Φ u := dom.Φ_smooth.contDiffAt (dom.U_open.mem_nhds huU)
  have hdet : 0 < (fderiv ℝ dom.Φ u).det := by
    rw [det_clm_p3]; exact dom.Φ_pos_jac u huU
  obtain ⟨e, he⟩ := clm_p3_toEquiv (fderiv ℝ dom.Φ u) hdet
  have hs : HasStrictFDerivAt dom.Φ (e : Point3 →L[ℝ] Point3) u := by
    rw [he]
    exact hsmooth.hasStrictFDerivAt
      (hsmooth.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (isOpen_unitBall3.mem_nhds hu)

public lemma SmoothBallDomain.isConnected_Ω (dom : SmoothBallDomain) : IsConnected dom.Ω := by
  have hconn : IsConnected unitBall3 := convex_unitBall3.isConnected ⟨0, by simp [unitBall3]⟩
  exact hconn.image dom.Φ
    (dom.Φ_smooth.continuousOn.mono (unitBall3_subset_closed.trans dom.ball_sub))

public lemma SmoothBallDomain.isCompact_closure_Ω (dom : SmoothBallDomain) :
    IsCompact (closure dom.Ω) := by
  have hcomp : IsCompact (dom.Φ '' closedUnitBall3) :=
    isCompact_closedUnitBall3.image_of_continuousOn
      (dom.Φ_smooth.continuousOn.mono dom.ball_sub)
  have hsub : closure dom.Ω ⊆ dom.Φ '' closedUnitBall3 :=
    closure_minimal (Set.image_mono unitBall3_subset_closed) hcomp.isClosed
  exact hcomp.of_isClosed_subset isClosed_closure hsub

public lemma SmoothBallDomain.volumePos_Ω (dom : SmoothBallDomain) :
    0 < (volume : Measure Point3) dom.Ω :=
  dom.isOpen_Ω.measure_pos volume ⟨dom.Φ 0, 0, by simp [unitBall3], rfl⟩

public lemma SmoothBallDomain.volumeFinite_Ω (dom : SmoothBallDomain) :
    (volume : Measure Point3) dom.Ω < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure) dom.isCompact_closure_Ω.measure_lt_top

/-- 球面坐标映射 $(r, \varphi, \theta) \mapsto (r\sin\varphi\cos\theta,
r\sin\varphi\sin\theta, r\cos\varphi)$。 -/
private noncomputable def sph (q : Point3) : Point3 :=
  ![q 0 * Real.sin (q 1) * Real.cos (q 2),
    q 0 * Real.sin (q 1) * Real.sin (q 2),
    q 0 * Real.cos (q 1)]

private lemma sph_smooth : ContDiff ℝ 2 sph := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : Point3 => x i) :=
    contDiff_pi.mp (contDiff_id : ContDiff ℝ 2 (id : Point3 → Point3))
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((hc 0).mul (Real.contDiff_sin.comp (hc 1))).mul (Real.contDiff_cos.comp (hc 2))
  · exact ((hc 0).mul (Real.contDiff_sin.comp (hc 1))).mul (Real.contDiff_sin.comp (hc 2))
  · exact (hc 0).mul (Real.contDiff_cos.comp (hc 1))

private lemma sph_norm_sq (q : Point3) :
    (q 0 * Real.sin (q 1) * Real.cos (q 2)) ^ 2 +
      (q 0 * Real.sin (q 1) * Real.sin (q 2)) ^ 2 +
      (q 0 * Real.cos (q 1)) ^ 2 = (q 0) ^ 2 := by
  calc (q 0 * Real.sin (q 1) * Real.cos (q 2)) ^ 2 +
        (q 0 * Real.sin (q 1) * Real.sin (q 2)) ^ 2 + (q 0 * Real.cos (q 1)) ^ 2
      = (q 0 * Real.sin (q 1)) ^ 2 * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2) +
        (q 0 * Real.cos (q 1)) ^ 2 := by ring
    _ = (q 0) ^ 2 * (Real.sin (q 1) ^ 2 + Real.cos (q 1) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]; ring
    _ = (q 0) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

private lemma hasDerivAt_line (q v : Point3) :
    HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
  have h : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  exact h.const_add q

private lemma hasDerivAt_comp_line {f : Point3 → Point3} {q v : Point3}
    (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f q v) 0 := by
  have hq : q + (0 : ℝ) • v = q := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • v) := by
    rw [hq]; exact hf.hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line q v)

private lemma sph_jac_eq (q : Point3) : jac3 sph q = (q 0) ^ 2 * Real.sin (q 1) := by
  have h0 : fderiv ℝ sph q (basisVec 0) =
      ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)] := by
    have hline : HasDerivAt (fun t : ℝ => sph (q + t • basisVec 0))
        ![Real.sin (q 1) * Real.cos (q 2),
          Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)] 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero, add_zero]
        simpa [mul_assoc] using
          ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).mul_const (Real.sin (q 1) * Real.cos (q 2))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero, add_zero]
        simpa [mul_assoc] using
          ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).mul_const (Real.sin (q 1) * Real.sin (q 2))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero, add_zero]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).mul_const (Real.cos (q 1))
    exact (hasDerivAt_comp_line (sph_smooth.differentiable (by norm_num) q)).unique hline
  have h1 : fderiv ℝ sph q (basisVec 1) =
      ![q 0 * Real.cos (q 1) * Real.cos (q 2),
        q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)] := by
    have hline : HasDerivAt (fun t : ℝ => sph (q + t • basisVec 1))
        ![q 0 * Real.cos (q 1) * Real.cos (q 2),
          q 0 * Real.cos (q 1) * Real.sin (q 2), -q 0 * Real.sin (q 1)] 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, add_zero]
        have hs : HasDerivAt (fun t : ℝ => Real.sin (q 1 + t)) (Real.cos (q 1)) 0 := by
          simpa [Function.comp_def, add_zero] using
            (Real.hasDerivAt_sin (q 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 1))
        simpa [mul_assoc] using (hs.const_mul (q 0)).mul_const (Real.cos (q 2))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, add_zero]
        have hs : HasDerivAt (fun t : ℝ => Real.sin (q 1 + t)) (Real.cos (q 1)) 0 := by
          simpa [Function.comp_def, add_zero] using
            (Real.hasDerivAt_sin (q 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 1))
        simpa [mul_assoc] using (hs.const_mul (q 0)).mul_const (Real.sin (q 2))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, add_zero]
        have hcs : HasDerivAt (fun t : ℝ => Real.cos (q 1 + t)) (-Real.sin (q 1)) 0 := by
          simpa [Function.comp_def, add_zero] using
            (Real.hasDerivAt_cos (q 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 1))
        simpa [mul_comm, neg_mul] using hcs.const_mul (q 0)
    exact (hasDerivAt_comp_line (sph_smooth.differentiable (by norm_num) q)).unique hline
  have h2 : fderiv ℝ sph q (basisVec 2) =
      ![-q 0 * Real.sin (q 1) * Real.sin (q 2),
        q 0 * Real.sin (q 1) * Real.cos (q 2), 0] := by
    have hline : HasDerivAt (fun t : ℝ => sph (q + t • basisVec 2))
        ![-q 0 * Real.sin (q 1) * Real.sin (q 2),
          q 0 * Real.sin (q 1) * Real.cos (q 2), 0] 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, add_zero]
        have hcs : HasDerivAt (fun t : ℝ => Real.cos (q 2 + t)) (-Real.sin (q 2)) 0 := by
          simpa [Function.comp_def, add_zero] using
            (Real.hasDerivAt_cos (q 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 2))
        simpa [mul_assoc, neg_mul] using hcs.const_mul (q 0 * Real.sin (q 1))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_eq_same, smul_eq_mul,
          mul_one, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, add_zero]
        have hs : HasDerivAt (fun t : ℝ => Real.sin (q 2 + t)) (Real.cos (q 2)) 0 := by
          simpa [Function.comp_def, add_zero] using
            (Real.hasDerivAt_sin (q 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 2))
        simpa [mul_assoc] using hs.const_mul (q 0 * Real.sin (q 1))
      · simp only [sph, Pi.add_apply, Pi.smul_apply, basisVec,
          Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), smul_eq_mul, mul_zero, add_zero]
        exact hasDerivAt_const (0 : ℝ) _
    exact (hasDerivAt_comp_line (sph_smooth.differentiable (by norm_num) q)).unique hline
  unfold jac3
  rw [h0, h1, h2]
  dsimp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc Real.sin (q 1) * Real.cos (q 2) *
          (q 0 * Real.cos (q 1) * Real.sin (q 2) * 0 -
            -q 0 * Real.sin (q 1) * (q 0 * Real.sin (q 1) * Real.cos (q 2))) +
        Real.sin (q 1) * Real.sin (q 2) *
          (-q 0 * Real.sin (q 1) * (-q 0 * Real.sin (q 1) * Real.sin (q 2)) -
            q 0 * Real.cos (q 1) * Real.cos (q 2) * 0) +
        Real.cos (q 1) *
          (q 0 * Real.cos (q 1) * Real.cos (q 2) * (q 0 * Real.sin (q 1) * Real.cos (q 2)) -
            q 0 * Real.cos (q 1) * Real.sin (q 2) * (-q 0 * Real.sin (q 1) * Real.sin (q 2)))
      = (q 0) ^ 2 * Real.sin (q 1) *
          ((Real.sin (q 1) ^ 2 + Real.cos (q 1) ^ 2) *
            (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2)) := by ring
    _ = (q 0) ^ 2 * Real.sin (q 1) := by
        rw [Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]

private noncomputable def sphBox : Set Point3 :=
  Set.univ.pi ![Ioo (0 : ℝ) 1, Ioo (0 : ℝ) Real.pi, Ioo (0 : ℝ) (2 * Real.pi)]

private noncomputable def sphClosedBox : Set Point3 :=
  Set.univ.pi ![Icc (0 : ℝ) 1, Icc (0 : ℝ) Real.pi, Icc (0 : ℝ) (2 * Real.pi)]

private lemma sph_mem_closed (q : Point3) (hq : q ∈ sphClosedBox) :
    sph q ∈ closedUnitBall3 := by
  have h0 := hq 0 (Set.mem_univ _)
  have hr : (q 0) ^ 2 ≤ 1 := by
    dsimp [Matrix.cons_val_zero] at h0
    nlinarith [h0.1, h0.2]
  change (q 0 * Real.sin (q 1) * Real.cos (q 2)) ^ 2 +
    (q 0 * Real.sin (q 1) * Real.sin (q 2)) ^ 2 + (q 0 * Real.cos (q 1)) ^ 2 ≤ 1
  rw [sph_norm_sq q]; exact hr

private lemma sph_injOn : Set.InjOn sph sphBox := by
  intro q1 hq1 q2 hq2 heq
  have hr1 : 0 < q1 0 := (hq1 0 (Set.mem_univ _)).1
  have hp1l : 0 < q1 1 := (hq1 1 (Set.mem_univ _)).1
  have hp1u : q1 1 < Real.pi := (hq1 1 (Set.mem_univ _)).2
  have ht1l : 0 < q1 2 := (hq1 2 (Set.mem_univ _)).1
  have ht1u : q1 2 < 2 * Real.pi := (hq1 2 (Set.mem_univ _)).2
  have hr2 : 0 < q2 0 := (hq2 0 (Set.mem_univ _)).1
  have hp2l : 0 < q2 1 := (hq2 1 (Set.mem_univ _)).1
  have hp2u : q2 1 < Real.pi := (hq2 1 (Set.mem_univ _)).2
  have ht2l : 0 < q2 2 := (hq2 2 (Set.mem_univ _)).1
  have ht2u : q2 2 < 2 * Real.pi := (hq2 2 (Set.mem_univ _)).2
  have hx : q1 0 * Real.sin (q1 1) * Real.cos (q1 2) = q2 0 * Real.sin (q2 1) * Real.cos (q2 2) :=
    congrFun heq 0
  have hy : q1 0 * Real.sin (q1 1) * Real.sin (q1 2) = q2 0 * Real.sin (q2 1) * Real.sin (q2 2) :=
    congrFun heq 1
  have hz : q1 0 * Real.cos (q1 1) = q2 0 * Real.cos (q2 1) := congrFun heq 2
  have hnorm1 := sph_norm_sq q1
  have hnorm2 := sph_norm_sq q2
  have hreq : q1 0 = q2 0 := by
    have hsq_eq : (q1 0) ^ 2 = (q2 0) ^ 2 := by
      rw [← hnorm1, ← hnorm2, hx, hy, hz]
    nlinarith
  have hcφ : Real.cos (q1 1) = Real.cos (q2 1) := by
    rw [hreq] at hz; exact mul_left_cancel₀ hr2.ne' hz
  have hφeq : q1 1 = q2 1 := by
    have := congrArg Real.arccos hcφ
    rwa [Real.arccos_cos hp1l.le hp1u.le, Real.arccos_cos hp2l.le hp2u.le] at this
  have hρ_pos : 0 < q2 0 * Real.sin (q2 1) := mul_pos hr2 (Real.sin_pos_of_pos_of_lt_pi hp2l hp2u)
  rw [hreq, hφeq] at hx hy
  have hcθ : Real.cos (q1 2) = Real.cos (q2 2) := mul_left_cancel₀ hρ_pos.ne' hx
  have hsθ : Real.sin (q1 2) = Real.sin (q2 2) := mul_left_cancel₀ hρ_pos.ne' hy
  have hθeq : q1 2 = q2 2 := by
    by_cases h1 : q1 2 ≤ Real.pi <;> by_cases h2 : q2 2 ≤ Real.pi
    · have := congrArg Real.arccos hcθ
      rwa [Real.arccos_cos ht1l.le h1, Real.arccos_cos ht2l.le h2] at this
    · have hp : 0 ≤ Real.sin (q1 2) := Real.sin_nonneg_of_nonneg_of_le_pi ht1l.le h1
      have hn : Real.sin (q2 2) < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := q2 2 - 2 * Real.pi)
          (by linarith) (by linarith)
        simpa [Real.sin_sub_two_pi] using h
      linarith
    · have hn : Real.sin (q1 2) < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := q1 2 - 2 * Real.pi)
          (by linarith) (by linarith)
        simpa [Real.sin_sub_two_pi] using h
      have hp : 0 ≤ Real.sin (q2 2) := Real.sin_nonneg_of_nonneg_of_le_pi ht2l.le h2
      linarith
    · have hc' : Real.cos (2 * Real.pi - q1 2) = Real.cos (2 * Real.pi - q2 2) := by
        simpa [Real.cos_two_pi_sub] using hcθ
      have := congrArg Real.arccos hc'
      rw [Real.arccos_cos (by linarith) (by linarith),
          Real.arccos_cos (by linarith) (by linarith)] at this
      linarith
  ext i; fin_cases i
  · exact hreq
  · exact hφeq
  · exact hθeq

private lemma sph_image_ae_eq :
    sph '' sphBox =ᵐ[volume] unitBall3 := by
  let S_bad : Set Point3 := {u | u 1 = 0}
  have hsub : unitBall3 \ S_bad ⊆ sph '' sphBox := by
    intro u ⟨hu, hy⟩
    let r := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
    have hρ_sq_pos : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
      have : (u 1) ^ 2 > 0 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg (u 0)]
    let ρ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_sq_pos
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (u 2)])
    have hr_lt : r < 1 := by
      have hu' : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 < 1 := hu
      have hsq : r ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hz_bd : -1 < u 2 / r ∧ u 2 / r < 1 := by
      have hsq : (u 2) ^ 2 < r ^ 2 := by
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
        nlinarith
      constructor
      · rw [lt_div_iff₀ hr_pos]; nlinarith
      · rw [div_lt_iff₀ hr_pos]; nlinarith
    let φ := Real.arccos (u 2 / r)
    have hφ_pos : 0 < φ := by
      rw [Real.arccos_pos]; exact hz_bd.2
    have hφ_lt : φ < Real.pi := by
      rw [Real.arccos_lt_pi]; exact hz_bd.1
    have hsinφ : r * Real.sin φ = ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (u 2 / r) ^ 2 = ρ ^ 2 / r ^ 2 := by
        have hsr : r ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := Real.sq_sqrt (by positivity)
        have hsρ : ρ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']; linarith
      rw [h1, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le, Real.sqrt_sq hr_pos.le,
        mul_div_cancel₀ _ hr_pos.ne']
    have hcosφ : r * Real.cos φ = u 2 := by
      rw [Real.cos_arccos hz_bd.1.le hz_bd.2.le, mul_div_cancel₀ _ hr_pos.ne']
    have hx_bd : -1 < u 0 / ρ ∧ u 0 / ρ < 1 := by
      have hsq : (u 0) ^ 2 < ρ ^ 2 := by
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (u 0) ^ 2 + (u 1) ^ 2)
        have : (u 1) ^ 2 > 0 := sq_pos_of_ne_zero hy
        linarith
      exact ⟨(lt_div_iff₀ hρ_pos).mpr (by nlinarith), (div_lt_iff₀ hρ_pos).mpr (by nlinarith)⟩
    let θ := if 0 < u 1 then Real.arccos (u 0 / ρ) else 2 * Real.pi - Real.arccos (u 0 / ρ)
    have hθ_in : θ ∈ Ioo 0 (2 * Real.pi) := by
      have ha0 : 0 < Real.arccos (u 0 / ρ) := Real.arccos_pos.mpr hx_bd.2
      have haπ : Real.arccos (u 0 / ρ) < Real.pi := Real.arccos_lt_pi.mpr hx_bd.1
      by_cases hypos : 0 < u 1
      · simp only [θ, ite_eq_left hypos]; exact ⟨ha0, by linarith⟩
      · simp only [θ, ite_eq_right hypos]; exact ⟨by linarith, by linarith⟩
    have hcosθ : ρ * Real.cos θ = u 0 := by
      by_cases hypos : 0 < u 1
      · simp [θ, hypos, Real.cos_arccos hx_bd.1.le hx_bd.2.le, mul_div_cancel₀ _ hρ_pos.ne']
      · simp [θ, hypos, Real.cos_two_pi_sub, Real.cos_arccos hx_bd.1.le hx_bd.2.le,
          mul_div_cancel₀ _ hρ_pos.ne']
    have hsinθ : ρ * Real.sin θ = u 1 := by
      have hsin_a : ρ * Real.sin (Real.arccos (u 0 / ρ)) = |u 1| := by
        rw [Real.sin_arccos]
        have h1 : 1 - (u 0 / ρ) ^ 2 = (u 1) ^ 2 / ρ ^ 2 := by
          have hsρ : ρ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hρ_pos.ne']; linarith
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ_pos.le,
          mul_div_cancel₀ _ hρ_pos.ne']
      by_cases hypos : 0 < u 1
      · simp only [θ, ite_eq_left hypos]
        rw [hsin_a, abs_of_pos hypos]
      · simp only [θ, ite_eq_right hypos, Real.sin_two_pi_sub, mul_neg]
        rw [hsin_a, abs_of_neg (lt_of_le_of_ne (not_lt.mp hypos) hy), neg_neg]
    refine ⟨![r, φ, θ],
      fun i _ => by fin_cases i <;> simp [hr_pos, hr_lt, hφ_pos, hφ_lt, hθ_in], ?_⟩
    ext i; fin_cases i
    · dsimp [sph]; rw [hsinφ, hcosθ]
    · dsimp [sph]; rw [hsinφ, hsinθ]
    · dsimp [sph]; exact hcosφ
  have hsup : sph '' sphBox ⊆ unitBall3 := by
    rintro _ ⟨q, hq, rfl⟩
    have hr0 := (hq 0 (Set.mem_univ _)).1
    have hr1 := (hq 0 (Set.mem_univ _)).2
    change (q 0 * Real.sin (q 1) * Real.cos (q 2)) ^ 2 +
      (q 0 * Real.sin (q 1) * Real.sin (q 2)) ^ 2 + (q 0 * Real.cos (q 1)) ^ 2 < 1
    rw [sph_norm_sq q]; nlinarith
  have hbad_zero : (volume : Measure Point3) S_bad = 0 := by
    have hset : S_bad = Set.univ.pi ![Set.univ, ({0} : Set ℝ), Set.univ] := by
      ext u; simp only [S_bad, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h i => by fin_cases i <;> simp [h], fun h => by simpa using h 1⟩
    rw [hset, MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Fin.prod_univ_three]
  rw [MeasureTheory.ae_eq_set]
  constructor
  · exact measure_mono_null (fun u ⟨h1, h2⟩ => absurd (hsup h1) h2) measure_empty
  · exact measure_mono_null (fun u ⟨h1, h2⟩ => by
      by_contra hnb; exact h2 (hsub ⟨h1, hnb⟩)) hbad_zero

/-- **三维光滑球同胚区域上的 Gauss 散度定理**（无条件证明）。 -/
public theorem gauss_theorem_smoothBallDomain (dom : SmoothBallDomain)
    {P Q R : Point3 → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) (hR : ContDiff ℝ 1 R) :
    dom.flux P Q R = ∫ x in dom.Ω, divergence P Q R x := by
  let ψ : Point3 → Point3 := dom.Φ ∘ sph
  let Uψ : Set Point3 := sph ⁻¹' dom.U
  have hUψ_open : IsOpen Uψ := dom.U_open.preimage sph_smooth.continuous
  have hbox_sub : sphClosedBox ⊆ Uψ := fun q hq => dom.ball_sub (sph_mem_closed q hq)
  have hψ_smooth : ContDiffOn ℝ 2 ψ Uψ := dom.Φ_smooth.comp sph_smooth.contDiffOn (fun _ h => h)
  let F := vectorField3 P Q R
  let A : Point3 → ℝ := fun q =>
    dot3 (F (ψ q)) (cross3 (fderiv ℝ ψ q (basisVec 1)) (fderiv ℝ ψ q (basisVec 2)))
  let B : Point3 → ℝ := fun q =>
    dot3 (F (ψ q)) (cross3 (fderiv ℝ ψ q (basisVec 2)) (fderiv ℝ ψ q (basisVec 0)))
  let C : Point3 → ℝ := fun q =>
    dot3 (F (ψ q)) (cross3 (fderiv ℝ ψ q (basisVec 0)) (fderiv ℝ ψ q (basisVec 1)))
  let G : Point3 → ℝ := fun q =>
    divergence P Q R (ψ q) * (jac3 dom.Φ (sph q) * ((q 0) ^ 2 * Real.sin (q 1)))
  have hjac_ψ : ∀ q ∈ sphClosedBox,
      dot3 (fderiv ℝ ψ q (basisVec 0))
        (cross3 (fderiv ℝ ψ q (basisVec 1)) (fderiv ℝ ψ q (basisVec 2))) =
      jac3 dom.Φ (sph q) * ((q 0) ^ 2 * Real.sin (q 1)) := by
    intro q hq
    have hΦd := (dom.Φ_smooth.contDiffAt
      (dom.U_open.mem_nhds (hbox_sub hq))).differentiableAt (by norm_num)
    have hsphd := sph_smooth.differentiable (by norm_num) q
    have hcomp : fderiv ℝ ψ q = (fderiv ℝ dom.Φ (sph q)).comp (fderiv ℝ sph q) :=
      (hΦd.hasFDerivAt.comp q hsphd.hasFDerivAt).fderiv
    have hdet : (fderiv ℝ ψ q).det = (fderiv ℝ dom.Φ (sph q)).det * (fderiv ℝ sph q).det := by
      rw [hcomp, ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
      exact LinearMap.det_comp _ _
    rw [← det_clm_p3, hdet, det_clm_p3, det_clm_p3]
    change jac3 dom.Φ (sph q) * jac3 sph q = _
    rw [sph_jac_eq]
  have hpiola : ∀ q ∈ sphClosedBox,
      HasDerivAt (fun r => A ![r, q 1, q 2]) (fderiv ℝ A q (basisVec 0)) (q 0) ∧
      HasDerivAt (fun φ => B ![q 0, φ, q 2]) (fderiv ℝ B q (basisVec 1)) (q 1) ∧
      HasDerivAt (fun θ => C ![q 0, q 1, θ]) (fderiv ℝ C q (basisVec 2)) (q 2) ∧
      fderiv ℝ A q (basisVec 0) + fderiv ℝ B q (basisVec 1) + fderiv ℝ C q (basisVec 2) = G q := by
    intro q hq
    have hψ2 := hψ_smooth.contDiffAt (hUψ_open.mem_nhds (hbox_sub hq))
    have hψ_d := hψ2.differentiableAt (by norm_num)
    have hdψ_d := (hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hF_d : ∀ k : Fin 3, HasFDerivAt (fun p => F (ψ p) k)
        ((fderiv ℝ (fun x => F x k) (ψ q)).comp (fderiv ℝ ψ q)) q := fun k => by
      fin_cases k
      · exact (hP.differentiable (by norm_num) (ψ q)).hasFDerivAt.comp q hψ_d.hasFDerivAt
      · exact (hQ.differentiable (by norm_num) (ψ q)).hasFDerivAt.comp q hψ_d.hasFDerivAt
      · exact (hR.differentiable (by norm_num) (ψ q)).hasFDerivAt.comp q hψ_d.hasFDerivAt
    have hψi_d : ∀ i : Fin 3, HasFDerivAt (fun p => fderiv ℝ ψ p (basisVec i))
        ((ContinuousLinearMap.apply ℝ Point3 (basisVec i)).comp (fderiv ℝ (fderiv ℝ ψ) q)) q :=
      fun i =>
        ((ContinuousLinearMap.apply ℝ Point3 (basisVec i) :
            (Point3 →L[ℝ] Point3) →L[ℝ] Point3).hasFDerivAt).comp q hdψ_d.hasFDerivAt
    have hsymm : ∀ i j : Fin 3,
        (fderiv ℝ (fderiv ℝ ψ) q (basisVec i)) (basisVec j) =
        (fderiv ℝ (fderiv ℝ ψ) q (basisVec j)) (basisVec i) := fun i j =>
      (hψ2.isSymmSndFDerivAt (by norm_num)).eq (basisVec i) (basisVec j)
    have hc_d : ∀ a b : Fin 3, HasFDerivAt
        (fun p => fderiv ℝ ψ p (basisVec a) b)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).comp
          ((ContinuousLinearMap.apply ℝ Point3 (basisVec a)).comp (fderiv ℝ (fderiv ℝ ψ) q))) q :=
      fun a b => by
        have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).hasFDerivAt.comp
          q (hψi_d a)
        simpa [Function.comp_def] using h
    have hcomp_d0 (i j : Fin 3) : HasFDerivAt
        (fun p => F (ψ p) 0 *
          cross3 (fderiv ℝ ψ p (basisVec i)) (fderiv ℝ ψ p (basisVec j)) 0) _ q :=
      (hF_d 0).mul (((hc_d i 1).mul (hc_d j 2)).sub ((hc_d i 2).mul (hc_d j 1)))
    have hcomp_d1 (i j : Fin 3) : HasFDerivAt
        (fun p => F (ψ p) 1 *
          cross3 (fderiv ℝ ψ p (basisVec i)) (fderiv ℝ ψ p (basisVec j)) 1) _ q :=
      (hF_d 1).mul (((hc_d i 2).mul (hc_d j 0)).sub ((hc_d i 0).mul (hc_d j 2)))
    have hcomp_d2 (i j : Fin 3) : HasFDerivAt
        (fun p => F (ψ p) 2 *
          cross3 (fderiv ℝ ψ p (basisVec i)) (fderiv ℝ ψ p (basisVec j)) 2) _ q :=
      (hF_d 2).mul (((hc_d i 0).mul (hc_d j 1)).sub ((hc_d i 1).mul (hc_d j 0)))
    have hA_d : HasFDerivAt A _ q := ((hcomp_d0 1 2).add (hcomp_d1 1 2)).add (hcomp_d2 1 2)
    have hB_d : HasFDerivAt B _ q := ((hcomp_d0 2 0).add (hcomp_d1 2 0)).add (hcomp_d2 2 0)
    have hC_d : HasFDerivAt C _ q := ((hcomp_d0 0 1).add (hcomp_d1 0 1)).add (hcomp_d2 0 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hline : HasDerivAt (fun r : ℝ => ![r, q 1, q 2]) (basisVec 0) (q 0) := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [basisVec] using hasDerivAt_id' (q 0)
        · simpa [basisVec] using hasDerivAt_const (q 0) (q 1)
        · simpa [basisVec] using hasDerivAt_const (q 0) (q 2)
      have heq : (![q 0, q 1, q 2] : Point3) = q := by ext i; fin_cases i <;> rfl
      have hfd : HasFDerivAt A (fderiv ℝ A q) ![q 0, q 1, q 2] := by
        rw [heq]; exact hA_d.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (q 0) hline
    · have hline : HasDerivAt (fun φ : ℝ => ![q 0, φ, q 2]) (basisVec 1) (q 1) := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [basisVec] using hasDerivAt_const (q 1) (q 0)
        · simpa [basisVec] using hasDerivAt_id' (q 1)
        · simpa [basisVec] using hasDerivAt_const (q 1) (q 2)
      have heq : (![q 0, q 1, q 2] : Point3) = q := by ext i; fin_cases i <;> rfl
      have hfd : HasFDerivAt B (fderiv ℝ B q) ![q 0, q 1, q 2] := by
        rw [heq]; exact hB_d.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (q 1) hline
    · have hline : HasDerivAt (fun θ : ℝ => ![q 0, q 1, θ]) (basisVec 2) (q 2) := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [basisVec] using hasDerivAt_const (q 2) (q 0)
        · simpa [basisVec] using hasDerivAt_const (q 2) (q 1)
        · simpa [basisVec] using hasDerivAt_id' (q 2)
      have heq : (![q 0, q 1, q 2] : Point3) = q := by ext i; fin_cases i <;> rfl
      have hfd : HasFDerivAt C (fderiv ℝ C q) ![q 0, q 1, q 2] := by
        rw [heq]; exact hC_d.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (q 2) hline
    · rw [hA_d.fderiv, hB_d.fderiv, hC_d.fderiv]
      have hdF : ∀ (k : Fin 3) (v : Point3),
          fderiv ℝ (fun x => F x k) (ψ q) v =
            partialDeriv (fun x => F x k) 0 (ψ q) * v 0 +
            partialDeriv (fun x => F x k) 1 (ψ q) * v 1 +
            partialDeriv (fun x => F x k) 2 (ψ q) * v 2 := fun k v => by
        have hv : v = v 0 • basisVec 0 + v 1 • basisVec 1 + v 2 • basisVec 2 := by
          ext i; fin_cases i <;> simp [basisVec]
        conv_lhs => rw [hv]
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul, partialDeriv]; ring
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, cross3]
      rw [hdF 0, hdF 0, hdF 0, hdF 1, hdF 1, hdF 1, hdF 2, hdF 2, hdF 2,
          hsymm 1 0, hsymm 2 0, hsymm 2 1]
      dsimp only [G, divergence, F, vectorField3, dot3, cross3, partialDeriv]
      rw [← hjac_ψ q hq]
      dsimp only [dot3, cross3]
      ring
  -- Smoothness of ∂_r A, ∂_φ B, ∂_θ C on sphClosedBox
  have hψ_c1 : ContDiffOn ℝ 1 ψ Uψ := hψ_smooth.of_le (by norm_num)
  have hproj : ∀ k : Fin 3, ContDiff ℝ 1 (fun x : Point3 => x k) :=
    contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : Point3 → Point3))
  have hψi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun p => fderiv ℝ ψ p (basisVec i)) Uψ := fun i =>
    (ContinuousLinearMap.apply ℝ Point3 (basisVec i)).contDiff.comp_contDiffOn
      (hψ_smooth.fderiv_of_isOpen hUψ_open (m := 1) (by norm_num))
  have hc : ∀ (i j k : Fin 3), ContDiffOn ℝ 1 (fun p => cross3 (fderiv ℝ ψ p (basisVec i))
      (fderiv ℝ ψ p (basisVec j)) k) Uψ := fun i j k => by
    fin_cases k
    · exact (((hproj 1).comp_contDiffOn (hψi i)).mul ((hproj 2).comp_contDiffOn (hψi j))).sub
        (((hproj 2).comp_contDiffOn (hψi i)).mul ((hproj 1).comp_contDiffOn (hψi j)))
    · exact (((hproj 2).comp_contDiffOn (hψi i)).mul ((hproj 0).comp_contDiffOn (hψi j))).sub
        (((hproj 0).comp_contDiffOn (hψi i)).mul ((hproj 2).comp_contDiffOn (hψi j)))
    · exact (((hproj 0).comp_contDiffOn (hψi i)).mul ((hproj 1).comp_contDiffOn (hψi j))).sub
        (((hproj 1).comp_contDiffOn (hψi i)).mul ((hproj 0).comp_contDiffOn (hψi j)))
  have hA_c1 : ContDiffOn ℝ 1 A Uψ :=
    (((hP.comp_contDiffOn hψ_c1).mul (hc 1 2 0)).add
      ((hQ.comp_contDiffOn hψ_c1).mul (hc 1 2 1))).add
      ((hR.comp_contDiffOn hψ_c1).mul (hc 1 2 2))
  have hB_c1 : ContDiffOn ℝ 1 B Uψ :=
    (((hP.comp_contDiffOn hψ_c1).mul (hc 2 0 0)).add
      ((hQ.comp_contDiffOn hψ_c1).mul (hc 2 0 1))).add
      ((hR.comp_contDiffOn hψ_c1).mul (hc 2 0 2))
  have hC_c1 : ContDiffOn ℝ 1 C Uψ :=
    (((hP.comp_contDiffOn hψ_c1).mul (hc 0 1 0)).add
      ((hQ.comp_contDiffOn hψ_c1).mul (hc 0 1 1))).add
      ((hR.comp_contDiffOn hψ_c1).mul (hc 0 1 2))
  let dA : Point3 → ℝ := fun q => fderiv ℝ A q (basisVec 0)
  let dB : Point3 → ℝ := fun q => fderiv ℝ B q (basisVec 1)
  let dC : Point3 → ℝ := fun q => fderiv ℝ C q (basisVec 2)
  have hdA_c : ContinuousOn dA sphClosedBox :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec 0)).continuous.comp_continuousOn
      (hA_c1.continuousOn_fderiv_of_isOpen hUψ_open (by norm_num))).mono hbox_sub
  have hdB_c : ContinuousOn dB sphClosedBox :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec 1)).continuous.comp_continuousOn
      (hB_c1.continuousOn_fderiv_of_isOpen hUψ_open (by norm_num))).mono hbox_sub
  have hdC_c : ContinuousOn dC sphClosedBox :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec 2)).continuous.comp_continuousOn
      (hC_c1.continuousOn_fderiv_of_isOpen hUψ_open (by norm_num))).mono hbox_sub
  have hbox_compact : IsCompact sphClosedBox := isCompact_univ_pi fun i => by
    fin_cases i <;> exact isCompact_Icc
  have hbox_ae : sphBox =ᵐ[volume] sphClosedBox := by
    have hsub : sphBox ⊆ sphClosedBox := fun q hq i hi => by
      have := hq i hi; fin_cases i <;> exact Ioo_subset_Icc_self this
    have hdiff : sphClosedBox \ sphBox ⊆
        Set.univ.pi ![({0} : Set ℝ), Set.univ, Set.univ] ∪
        Set.univ.pi ![({1} : Set ℝ), Set.univ, Set.univ] ∪
        Set.univ.pi ![Set.univ, ({0} : Set ℝ), Set.univ] ∪
        Set.univ.pi ![Set.univ, ({Real.pi} : Set ℝ), Set.univ] ∪
        Set.univ.pi ![Set.univ, Set.univ, ({0} : Set ℝ)] ∪
        Set.univ.pi ![Set.univ, Set.univ, ({2 * Real.pi} : Set ℝ)] := by
      intro q ⟨hcl, hnb⟩
      by_contra hnot
      apply hnb
      intro i _
      have hci := hcl i (Set.mem_univ _)
      fin_cases i
      · have h0 : q 0 ≠ 0 := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          fun j _ => by fin_cases j <;> simp [h])))))
        have h1 : q 0 ≠ 1 := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          fun j _ => by fin_cases j <;> simp [h])))))
        exact ⟨lt_of_le_of_ne hci.1 h0.symm, lt_of_le_of_ne hci.2 h1⟩
      · have h0 : q 1 ≠ 0 := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inr
          fun j _ => by fin_cases j <;> simp [h]))))
        have h1 : q 1 ≠ Real.pi := fun h => hnot (Or.inl (Or.inl (Or.inr
          fun j _ => by fin_cases j <;> simp [h])))
        exact ⟨lt_of_le_of_ne hci.1 h0.symm, lt_of_le_of_ne hci.2 h1⟩
      · have h0 : q 2 ≠ 0 := fun h => hnot (Or.inl (Or.inr
          fun j _ => by fin_cases j <;> simp [h]))
        have h1 : q 2 ≠ 2 * Real.pi := fun h => hnot (Or.inr
          fun j _ => by fin_cases j <;> simp [h])
        exact ⟨lt_of_le_of_ne hci.1 h0.symm, lt_of_le_of_ne hci.2 h1⟩
    have hnull : (volume : Measure Point3) (sphClosedBox \ sphBox) = 0 := by
      refine measure_mono_null hdiff ?_
      repeat refine measure_union_null ?_ ?_
      all_goals rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp [Fin.prod_univ_three]
    have heq_set : sphClosedBox \ (sphClosedBox \ sphBox) = sphBox := by
      ext x; constructor
      · intro ⟨hx, hn⟩; by_contra hnb; exact hn ⟨hx, hnb⟩
      · intro hx; exact ⟨hsub hx, fun h => h.2 hx⟩
    rw [← heq_set]
    exact sdiff_null_ae_eq_self hnull
  -- Step 1: ∫_sphBox G = ∫_sphBox dA + ∫_sphBox dB + ∫_sphBox dC
  have hdA_int : IntegrableOn dA sphBox volume :=
    (hdA_c.integrableOn_compact hbox_compact).congr_set_ae hbox_ae
  have hdB_int : IntegrableOn dB sphBox volume :=
    (hdB_c.integrableOn_compact hbox_compact).congr_set_ae hbox_ae
  have hdC_int : IntegrableOn dC sphBox volume :=
    (hdC_c.integrableOn_compact hbox_compact).congr_set_ae hbox_ae
  have hsum_int : ∫ q in sphBox, G q =
      (∫ q in sphBox, dA q) + (∫ q in sphBox, dB q) + (∫ q in sphBox, dC q) := by
    have hcongr : ∫ q in sphBox, G q = ∫ q in sphBox, ((dA q + dB q) + dC q) :=
      setIntegral_congr_fun
        (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo)
        fun q hq => ((hpiola q (fun i hi => by
          have := hq i hi; fin_cases i <;> exact Ioo_subset_Icc_self this)).2.2.2).symm
    have hadd1 : ∫ q in sphBox, ((dA q + dB q) + dC q) =
        (∫ q in sphBox, (dA q + dB q)) + (∫ q in sphBox, dC q) :=
      integral_add (μ := volume.restrict sphBox) (hdA_int.add hdB_int) hdC_int
    have hadd2 : ∫ q in sphBox, (dA q + dB q) =
        (∫ q in sphBox, dA q) + (∫ q in sphBox, dB q) :=
      integral_add (μ := volume.restrict sphBox) hdA_int hdB_int
    rw [hcongr, hadd1, hadd2]
  -- Helper: evaluate 3D box integral as iterated integral over any chosen coordinate
  have hsplit : ∀ (f : Point3 → ℝ) (hf_c : ContinuousOn f sphClosedBox)
      (a b : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
      (e : Point3 ≃ᵐ (ℝ × (ℝ × ℝ)))
      (hmp : MeasurePreserving e volume (volume.prod volume))
      (hab : a ≤ b) (hpre : e ⁻¹' (Ioo a b ×ˢ s) = sphBox),
      ∫ q in sphBox, f q = ∫ p in s, ∫ t in a..b, f (e.symm (t, p)) := by
    intro f hf_c a b s hs e hmp hab hpre
    have hint : IntegrableOn f sphBox volume :=
      (hf_c.integrableOn_compact hbox_compact).congr_set_ae hbox_ae
    have hmeas_sphBox : MeasurableSet sphBox :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
    have hmeas_box : MeasurableSet (Ioo a b ×ˢ s) := measurableSet_Ioo.prod hs
    have hrew : ∫ q in sphBox, f q =
        ∫ x in Ioo a b ×ˢ s, f (e.symm x) ∂(volume.prod volume) := by
      rw [← integral_indicator hmeas_sphBox, ← integral_indicator hmeas_box]
      rw [← hmp.integral_comp' (g := (Ioo a b ×ˢ s).indicator (fun x => f (e.symm x)))]
      congr 1; ext q
      have hmem : e q ∈ Ioo a b ×ˢ s ↔ q ∈ sphBox := by
        rw [← Set.mem_preimage, hpre]
      by_cases hq : q ∈ sphBox
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem.mpr hq), e.symm_apply_apply]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hmem.mp hq)]
    have hint_prod : Integrable (fun x : ℝ × (ℝ × ℝ) => f (e.symm x))
        ((volume.restrict (Ioo a b)).prod (volume.restrict s)) := by
      rw [Measure.prod_restrict]
      have hpre_symm : e.symm ⁻¹' sphBox = Ioo a b ×ˢ s := by ext x; simp [← hpre]
      rw [← IntegrableOn, ← hpre_symm]
      exact (hmp.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding |>.mpr hint
    rw [hrew, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod]
    refine setIntegral_congr_fun hs fun p _ => ?_
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hbox_to_iter0 : ∀ (f : Point3 → ℝ), ContinuousOn f sphClosedBox →
      ∫ q in sphBox, f q =
        ∫ p in Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
          ∫ r in (0 : ℝ)..1, f ![r, p.1, p.2] := by
    intro f hf_c
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
    let e : Point3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
      e1.trans ((MeasurableEquiv.refl ℝ).prodCongr
        (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurePreserving.id volume).prod
          ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurePreserving.id volume).prod
              (volume_preserving_funUnique (Fin 1) ℝ)))))
    have hpre : e ⁻¹' (Ioo 0 1 ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi))) = sphBox := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, sphBox, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption,
        fun h => ⟨h 0, h 1, h 2⟩⟩
    refine (hsplit f hf_c 0 1 (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi))
      (measurableSet_Ioo.prod measurableSet_Ioo) e hmp (by norm_num) hpre).trans ?_
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ =>
      intervalIntegral.integral_congr fun r _ => by congr 1; ext i; fin_cases i <;> rfl
  have hbox_to_iter1 : ∀ (f : Point3 → ℝ), ContinuousOn f sphClosedBox →
      ∫ q in sphBox, f q =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
          ∫ φ in (0 : ℝ)..Real.pi, f ![p.1, φ, p.2] := by
    intro f hf_c
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
    let e : Point3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
      e1.trans ((MeasurableEquiv.refl ℝ).prodCongr
        (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).trans
        ((MeasurePreserving.id volume).prod
          ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurePreserving.id volume).prod
              (volume_preserving_funUnique (Fin 1) ℝ)))))
    have hpre : e ⁻¹' (Ioo 0 Real.pi ×ˢ (Ioo 0 1 ×ˢ Ioo 0 (2 * Real.pi))) = sphBox := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, sphBox, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨h1, h0, h2⟩ i => by fin_cases i <;> assumption,
        fun h => ⟨h 1, h 0, h 2⟩⟩
    refine (hsplit f hf_c 0 Real.pi (Ioo 0 1 ×ˢ Ioo 0 (2 * Real.pi))
      (measurableSet_Ioo.prod measurableSet_Ioo) e hmp Real.pi_pos.le hpre).trans ?_
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ =>
      intervalIntegral.integral_congr fun φ _ => by congr 1; ext i; fin_cases i <;> rfl
  have hbox_to_iter2 : ∀ (f : Point3 → ℝ), ContinuousOn f sphClosedBox →
      ∫ q in sphBox, f q =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), f ![p.1, p.2, θ] := by
    intro f hf_c
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
    let e : Point3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
      e1.trans ((MeasurableEquiv.refl ℝ).prodCongr
        (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        ((MeasurePreserving.id volume).prod
          ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurePreserving.id volume).prod
              (volume_preserving_funUnique (Fin 1) ℝ)))))
    have hpre : e ⁻¹' (Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 1 ×ˢ Ioo 0 Real.pi)) = sphBox := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, sphBox, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨h2, h0, h1⟩ i => by fin_cases i <;> assumption,
        fun h => ⟨h 2, h 0, h 1⟩⟩
    refine (hsplit f hf_c 0 (2 * Real.pi) (Ioo 0 1 ×ˢ Ioo 0 Real.pi)
      (measurableSet_Ioo.prod measurableSet_Ioo) e hmp (by positivity) hpre).trans ?_
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ =>
      intervalIntegral.integral_congr fun θ _ => by congr 1; ext i; fin_cases i <;> rfl
  have hdA_eq : ∫ q in sphBox, dA q = dom.flux P Q R := by
    rw [hbox_to_iter0 dA hdA_c]
    have hinner : ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
        ∫ r in (0 : ℝ)..1, dA ![r, p.1, p.2] =
          dot3 (vectorField3 P Q R (dom.bdParam p))
            (cross3 (partialU dom.bdParam p) (partialV dom.bdParam p)) := by
      intro p hp
      have hpm : ∀ r ∈ Set.Icc (0 : ℝ) 1,
          (![r, p.1, p.2] : Point3) ∈ sphClosedBox := fun r hr i _ =>
        by fin_cases i <;> simp [hr, hp.1.1.le, hp.1.2.le, hp.2.1.le, hp.2.2.le]
      have hInt : IntervalIntegrable (fun r => dA ![r, p.1, p.2]) volume 0 1 :=
        (hdA_c.comp (continuousOn_pi.mpr fun i => by fin_cases i <;> fun_prop)
          fun r hr => hpm r hr).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => A ![r, p.1, p.2])
        (fun r hr => by
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, dA] using (hpiola ![r, p.1, p.2]
              (hpm r (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr))).1)
        hInt]
      have hA0 : A ![0, p.1, p.2] = 0 := by
        have hψ2 : fderiv ℝ ψ ![0, p.1, p.2] (basisVec 1) = 0 := by
          have hΦd := (dom.Φ_smooth.contDiffAt
            (dom.U_open.mem_nhds (hbox_sub (hpm 0 (by norm_num))))).differentiableAt (by norm_num)
          have hcomp := (hΦd.hasFDerivAt.comp ![0, p.1, p.2]
            (sph_smooth.differentiable (by norm_num) _).hasFDerivAt).fderiv
          change fderiv ℝ (dom.Φ ∘ sph) _ _ = 0
          rw [hcomp, ContinuousLinearMap.comp_apply]
          have hds : fderiv ℝ sph ![0, p.1, p.2] (basisVec 1) = 0 := by
            have hconst : (fun t : ℝ => sph (![0, p.1, p.2] + t • basisVec 1)) =
                fun _ => (0 : Point3) := by
              ext t i; fin_cases i <;> simp [sph, basisVec]
            have hline : HasDerivAt (fun t : ℝ => sph (![0, p.1, p.2] + t • basisVec 1)) 0 0 := by
              rw [hconst]; exact hasDerivAt_const (0 : ℝ) 0
            exact (hasDerivAt_comp_line (sph_smooth.differentiable (by norm_num) _)).unique hline
          rw [hds, map_zero]
        dsimp [A]; rw [hψ2]; simp [cross3, dot3]
      have hA1 : A ![1, p.1, p.2] = dot3 (vectorField3 P Q R (dom.bdParam p))
          (cross3 (partialU dom.bdParam p) (partialV dom.bdParam p)) := by
        have hψ_bd : ψ ![1, p.1, p.2] = dom.bdParam p := by
          simp [ψ, sph, SmoothBallDomain.bdParam]
        have hfun : (fun q : ℝ × ℝ => ψ ![1, q.1, q.2]) = dom.bdParam := by
          ext q i; fin_cases i <;> simp [ψ, sph, SmoothBallDomain.bdParam]
        have harg_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => (![1, q.1, q.2] : Point3)) p :=
          differentiableAt_pi.mpr fun i => by
            fin_cases i
            · exact differentiableAt_const _
            · exact differentiableAt_fst
            · exact differentiableAt_snd
        have hψ_at_1 : DifferentiableAt ℝ ψ ![1, p.1, p.2] :=
          (hψ_smooth.contDiffAt
            (hUψ_open.mem_nhds (hbox_sub (hpm 1 (by norm_num))))).differentiableAt (by norm_num)
        have hbd_diff : DifferentiableAt ℝ dom.bdParam p := by
          rw [← hfun]
          exact DifferentiableAt.comp (g := ψ) (f := fun q : ℝ × ℝ => (![1, q.1, q.2] : Point3))
            p hψ_at_1 harg_diff
        have hu_eq : fderiv ℝ ψ ![1, p.1, p.2] (basisVec 1) = partialU dom.bdParam p := by
          have hline := hasDerivAt_comp_line (v := basisVec 1) hψ_at_1
          have hline2 : HasDerivAt (fun t : ℝ => dom.bdParam (p.1 + t, p.2))
              (partialU dom.bdParam p) 0 := by
            have hcurve : HasDerivAt (fun t : ℝ => (p.1 + t, p.2)) (1, 0) (0 : ℝ) :=
              ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2)
            have hp0 : (p.1 + (0 : ℝ), p.2) = p := by simp
            have hbd_fd : HasFDerivAt dom.bdParam (fderiv ℝ dom.bdParam p)
                (p.1 + (0 : ℝ), p.2) := by
              rw [hp0]; exact hbd_diff.hasFDerivAt
            exact hbd_fd.comp_hasDerivAt (0 : ℝ) hcurve
          have hfeq : (fun t : ℝ => ψ (![1, p.1, p.2] + t • basisVec 1)) =
              fun t => dom.bdParam (p.1 + t, p.2) := by
            ext t
            dsimp only [ψ, Function.comp_apply, SmoothBallDomain.bdParam]
            congr 1; ext i; fin_cases i <;> simp [sph, basisVec]
          rw [hfeq] at hline
          exact hline.unique hline2
        have hv_eq : fderiv ℝ ψ ![1, p.1, p.2] (basisVec 2) = partialV dom.bdParam p := by
          have hline := hasDerivAt_comp_line (v := basisVec 2) hψ_at_1
          have hline2 : HasDerivAt (fun t : ℝ => dom.bdParam (p.1, p.2 + t))
              (partialV dom.bdParam p) 0 := by
            have hcurve : HasDerivAt (fun t : ℝ => (p.1, p.2 + t)) (0, 1) (0 : ℝ) :=
              (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
            have hp0 : (p.1, p.2 + (0 : ℝ)) = p := by simp
            have hbd_fd : HasFDerivAt dom.bdParam (fderiv ℝ dom.bdParam p)
                (p.1, p.2 + (0 : ℝ)) := by
              rw [hp0]; exact hbd_diff.hasFDerivAt
            exact hbd_fd.comp_hasDerivAt (0 : ℝ) hcurve
          have hfeq : (fun t : ℝ => ψ (![1, p.1, p.2] + t • basisVec 2)) =
              fun t => dom.bdParam (p.1, p.2 + t) := by
            ext t
            dsimp only [ψ, Function.comp_apply, SmoothBallDomain.bdParam]
            congr 1; ext i; fin_cases i <;> simp [sph, basisVec]
          rw [hfeq] at hline
          exact hline.unique hline2
        dsimp [A, F]; rw [hψ_bd, hu_eq, hv_eq]
      rw [hA1, hA0, sub_zero]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hinner
  have hdB_eq : ∫ q in sphBox, dB q = 0 := by
    rw [hbox_to_iter1 dB hdB_c]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have hpm : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, (![p.1, φ, p.2] : Point3) ∈ sphClosedBox :=
      fun φ hφ i _ => by fin_cases i <;> simp [hφ, hp.1.1.le, hp.1.2.le, hp.2.1.le, hp.2.2.le]
    have hInt : IntervalIntegrable (fun φ => dB ![p.1, φ, p.2]) volume 0 Real.pi :=
      (hdB_c.comp (continuousOn_pi.mpr fun i => by fin_cases i <;> fun_prop)
        fun φ hφ => hpm φ hφ).intervalIntegrable_of_Icc Real.pi_pos.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => B ![p.1, φ, p.2])
      (fun φ hφ => by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, dB] using (hpiola ![p.1, φ, p.2]
            (hpm φ (by simpa [Set.uIcc_of_le Real.pi_pos.le] using hφ))).2.1)
      hInt]
    have hB_zero : ∀ φ : ℝ, Real.sin φ = 0 → (![p.1, φ, p.2] : Point3) ∈ sphClosedBox →
        B ![p.1, φ, p.2] = 0 := fun φ hsin hmem => by
      have hψ2 : fderiv ℝ ψ ![p.1, φ, p.2] (basisVec 2) = 0 := by
        have hΦd := (dom.Φ_smooth.contDiffAt
          (dom.U_open.mem_nhds (hbox_sub hmem))).differentiableAt (by norm_num)
        have hcomp := (hΦd.hasFDerivAt.comp ![p.1, φ, p.2]
          (sph_smooth.differentiable (by norm_num) _).hasFDerivAt).fderiv
        change fderiv ℝ (dom.Φ ∘ sph) _ _ = 0
        rw [hcomp, ContinuousLinearMap.comp_apply]
        have hds : fderiv ℝ sph ![p.1, φ, p.2] (basisVec 2) = 0 := by
          have hconst : (fun t : ℝ => sph (![p.1, φ, p.2] + t • basisVec 2)) =
              fun _ => sph ![p.1, φ, p.2] := by
            ext t i; fin_cases i <;> simp [sph, basisVec, hsin]
          have hline : HasDerivAt (fun t : ℝ => sph (![p.1, φ, p.2] + t • basisVec 2)) 0 0 := by
            rw [hconst]; exact hasDerivAt_const (0 : ℝ) _
          exact (hasDerivAt_comp_line (sph_smooth.differentiable (by norm_num) _)).unique hline
        rw [hds, map_zero]
      dsimp [B]; rw [hψ2]; simp [cross3, dot3]
    rw [hB_zero Real.pi Real.sin_pi (hpm Real.pi ⟨Real.pi_pos.le, le_rfl⟩),
        hB_zero 0 Real.sin_zero (hpm 0 ⟨le_rfl, Real.pi_pos.le⟩), sub_zero]
  have hdC_eq : ∫ q in sphBox, dC q = 0 := by
    rw [hbox_to_iter2 dC hdC_c]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have hpm : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (![p.1, p.2, θ] : Point3) ∈ sphClosedBox :=
      fun θ hθ i _ => by fin_cases i <;> simp [hθ, hp.1.1.le, hp.1.2.le, hp.2.1.le, hp.2.2.le]
    have hInt : IntervalIntegrable (fun θ => dC ![p.1, p.2, θ]) volume 0 (2 * Real.pi) :=
      (hdC_c.comp (continuousOn_pi.mpr fun i => by fin_cases i <;> fun_prop)
        fun θ hθ => hpm θ hθ).intervalIntegrable_of_Icc (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => C ![p.1, p.2, θ])
      (fun θ hθ => by
        have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, dC] using (hpiola ![p.1, p.2, θ] (hpm θ hθ')).2.2.1)
      hInt]
    have hper : C ![p.1, p.2, 2 * Real.pi] = C ![p.1, p.2, 0] := by
      have hs : sph ![p.1, p.2, 2 * Real.pi] = sph ![p.1, p.2, 0] := by
        ext i; fin_cases i <;> simp [sph]
      have hfd_eq : ∀ i : Fin 3, i ≠ 2 →
          fderiv ℝ ψ ![p.1, p.2, 2 * Real.pi] (basisVec i) =
          fderiv ℝ ψ ![p.1, p.2, 0] (basisVec i) := fun i hi => by
        have hper_ψ : ∀ t : ℝ, ψ (![p.1, p.2, 2 * Real.pi] + t • basisVec i) =
            ψ (![p.1, p.2, 0] + t • basisVec i) := fun t => by
          dsimp only [ψ, Function.comp_apply]
          congr 1; ext j; fin_cases j <;> fin_cases i <;>
            simp [sph, basisVec] at hi ⊢
        have hl1 := hasDerivAt_comp_line (v := basisVec i)
          ((hψ_smooth.contDiffAt (hUψ_open.mem_nhds (hbox_sub (hpm (2 * Real.pi)
            ⟨by positivity, le_rfl⟩)))).differentiableAt (by norm_num))
        have hl2 := hasDerivAt_comp_line (v := basisVec i)
          ((hψ_smooth.contDiffAt (hUψ_open.mem_nhds (hbox_sub (hpm 0
            ⟨le_rfl, by positivity⟩)))).differentiableAt (by norm_num))
        exact (hl1.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => (hper_ψ t).symm)).unique hl2
      dsimp [C, ψ]; rw [hs, hfd_eq 0 (by decide), hfd_eq 1 (by decide)]
    linarith
  -- Step 2: Two-step change of variables from sphBox to unitBall3 to dom.Ω
  have hcov2 : ∫ x in dom.Ω, divergence P Q R x =
      ∫ u in unitBall3, divergence P Q R (dom.Φ u) * jac3 dom.Φ u := by
    have hc := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_unitBall3.measurableSet (f := dom.Φ) (f' := fderiv ℝ dom.Φ)
      (fun u hu => ((dom.Φ_smooth.contDiffAt
        (dom.U_open.mem_nhds (dom.ball_sub (unitBall3_subset_closed hu)))).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (dom.Φ_inj.mono (unitBall3_subset_closed.trans dom.ball_sub))
      (divergence P Q R)
    rw [SmoothBallDomain.Ω, hc]
    refine setIntegral_congr_fun isOpen_unitBall3.measurableSet fun u hu => ?_
    rw [det_clm_p3]
    change |jac3 dom.Φ u| • divergence P Q R (dom.Φ u) = _
    rw [abs_of_pos (dom.Φ_pos_jac u (dom.ball_sub (unitBall3_subset_closed hu))),
      smul_eq_mul, mul_comm]
  rw [hcov2, ← setIntegral_congr_set sph_image_ae_eq]
  have hmeas_sphBox : MeasurableSet sphBox :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
  have hcov1 := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hmeas_sphBox
    (f := sph) (f' := fderiv ℝ sph)
    (fun q _ => (sph_smooth.differentiable (by norm_num) q).hasFDerivAt.hasFDerivWithinAt)
    sph_injOn
    (fun u => divergence P Q R (dom.Φ u) * jac3 dom.Φ u)
  rw [hcov1]
  have hG_eq : ∫ q in sphBox, |(fderiv ℝ sph q).det| •
        (divergence P Q R (dom.Φ (sph q)) * jac3 dom.Φ (sph q)) = ∫ q in sphBox, G q := by
    refine setIntegral_congr_fun hmeas_sphBox fun q hq => ?_
    have hr : 0 < q 0 := (hq 0 (Set.mem_univ _)).1
    have hsin : 0 < Real.sin (q 1) :=
      Real.sin_pos_of_pos_of_lt_pi (hq 1 (Set.mem_univ _)).1 (hq 1 (Set.mem_univ _)).2
    rw [det_clm_p3, show dot3 (fderiv ℝ sph q (basisVec 0))
        (cross3 (fderiv ℝ sph q (basisVec 1)) (fderiv ℝ sph q (basisVec 2))) = jac3 sph q from rfl,
      sph_jac_eq, abs_of_pos (mul_pos (sq_pos_of_pos hr) hsin), smul_eq_mul]
    dsimp only [G, ψ, Function.comp_apply]; ring
  rw [hG_eq, hsum_int, hdA_eq, hdB_eq, hdC_eq, add_zero, add_zero]

end awesome_exams.ma102a.vector_calculus
