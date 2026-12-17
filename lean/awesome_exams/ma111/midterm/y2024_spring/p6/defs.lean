module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Algebra.Bilinear

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p6

@[expose] public section

open scoped TensorProduct

/-!
# 2024 春 高等代数 II 期中 第 6 题：定义

题面：设 $k$ 为交换环，$M$ 是有限自由 $k$-模，带有一个同态
$\Delta : M \to M \otimes_k M$。题面称 $(M, \Delta)$ 为 "cocommutative"，
如果图交换：从 $M$ 经 $\Delta$ 到 $M \otimes M$，再分别沿
$\Delta \otimes \mathrm{id}_M$ 与 $\mathrm{id}_M \otimes \Delta$ 到
$M \otimes M \otimes M$ 的两条路径相等，即
$$(\Delta \otimes \mathrm{id}_M) \circ \Delta = (\mathrm{id}_M \otimes \Delta) \circ \Delta .$$

## 语义裁决（题面术语混用）

题面把上面这个图交换的性质称为 "cocommutative"，但按标准术语这是
**余结合性（coassociativity）**；标准术语中的 **cocommutative** 指
**twist 对称** $\tau \circ \Delta = \Delta$，其中 $\tau : M \otimes M \to M \otimes M$，
$x \otimes y \mapsto y \otimes x$（`TensorProduct.comm`）。题面 6-1 的图表达的是
余结合性；而 6-2 的命题 “$(M^*, \phi)$ 交换 $\iff (M, \Delta)$ 是 cocommutative”
是标准对偶命题，其中的 "cocommutative" 必须按 twist 对称理解：

- 6-1 形式化为 `IsCoassoc (delta K)`：题面 6-1 给定的矩阵余代数 $\Delta$
  （由 $M_2(k)$ 的矩阵乘法取对偶得到的余乘法）满足余结合性；但它的 twist 对称
  **不**成立（例如 $\Delta(a) = a \otimes a + b \otimes c$，twist 后为
  $a \otimes a + c \otimes b \neq \Delta(a)$），故不能把 6-1 形式化为 twist 对称。
- 6-2 形式化为 `IsCommutativeConv Δ ↔ IsCocommutative Δ`（twist 对称）：
  这是标准对偶命题。若把 6-2 的 "cocommutative" 解释为余结合，则对题面给定的
  矩阵余代数不成立（$M^*$ 的乘法非交换），故 6-2 必须按 twist 理解。

因此，本单元两小问中的 "cocommutative" 按题面图 / 标准对偶分别取
**余结合** 与 **twist 对称** 两种含义；两条命题均为真，且各自对应题面的
数学内容。

## 定义列表

- `IsCoassoc Δ`：余结合性
  $(\Delta \otimes \mathrm{id}) \circ \Delta = (\mathrm{id} \otimes \Delta) \circ \Delta$
  （用 `TensorProduct.assoc` 将两边视为 $M \to M \otimes (M \otimes M)$ 的线性映射）；
- `conv Δ f g`：$M^* \to k$，$m \mapsto (f \otimes g)(\Delta(m))$；
- `IsCommutativeConv Δ`：$\forall f, g \in M^*,\ \mathrm{conv}\, \Delta\, f\, g =
  \mathrm{conv}\, \Delta\, g\, f$，即 6-2 中 $(M^*, \phi)$ 交换
  （$\phi(f \otimes g) = \phi(g \otimes f)$）；
- `IsCocommutative Δ`：twist 对称 $\forall m,\ \tau(\Delta m) = \Delta m$；
- `basis4 K`：$k^4 = \mathrm{Fin}\, 4 \to K$ 的标准基 `Pi.basisFun K (Fin 4)`，
  其中 `basis4 K 0, 1, 2, 3` 分别对应题面的 $a, b, c, d$；
- `delta K`：6-1 给定的 $\Delta$，由基 $a, b, c, d$ 上的取值经
  `Module.Basis.constr` 线性延拓得到。
-/

/-- 余结合性（coassociativity）：
$$(\Delta \otimes \mathrm{id}_M) \circ \Delta = (\mathrm{id}_M \otimes \Delta) \circ \Delta,$$
即 `TensorProduct.assoc` 把 $\Delta \otimes \mathrm{id}$ 一侧的 $(M \otimes M) \otimes M$
搬到 $M \otimes (M \otimes M)$ 后两边相等。这里 `TensorProduct.map Δ id` 是
$\Delta \otimes \mathrm{id}_M : M \otimes M \to (M \otimes M) \otimes M$，
`TensorProduct.map id Δ` 是 $\mathrm{id}_M \otimes \Delta : M \otimes M \to M \otimes (M \otimes M)$。

按题面 6-1 的图示（题面误称该性质为 "cocommutative"；标准术语中它是
**余结合性**，而 cocommutative 指 twist 对称 `IsCocommutative`）。 -/
def IsCoassoc.{u, v} {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]
    (Δ : M →ₗ[K] TensorProduct K M M) : Prop :=
  (TensorProduct.assoc K M M M).toLinearMap.comp
      ((TensorProduct.map Δ (LinearMap.id : M →ₗ[K] M)).comp Δ) =
    (TensorProduct.map (LinearMap.id : M →ₗ[K] M) Δ).comp Δ

/-- 6-2 中的线性映射 $\mathrm{conv}\, \Delta\, f\, g : M \to k$，
$m \mapsto (f \otimes g)(\Delta(m))$。这里 $f, g \in M^* = \operatorname{Hom}_k(M, k)$，
$f \otimes g : M \otimes M \to k \otimes k$（`TensorProduct.map f g`），
$k \otimes k \to k$ 是 $k$ 的乘法（`LinearMap.mul' K K`）；三者复合得到
$m \mapsto (f \otimes g)(\Delta(m))$。 -/
def conv.{u, v} {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]
    (Δ : M →ₗ[K] TensorProduct K M M) (f g : Module.Dual K M) : Module.Dual K M :=
  ((LinearMap.mul' K K).comp (TensorProduct.map f g)).comp Δ

/-- 6-2 中 $(M^*, \phi)$ 的**交换性**（题面：$\phi(f \otimes g) = \phi(g \otimes f)$
对所有 $f, g \in M^*$）：即对偶乘法 `conv Δ` 对称，对任意 $f, g \in M^*$ 有
$\mathrm{conv}\, \Delta\, f\, g = \mathrm{conv}\, \Delta\, g\, f$。 -/
def IsCommutativeConv.{u, v} {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M]
    [Module K M] (Δ : M →ₗ[K] TensorProduct K M M) : Prop :=
  ∀ f g : Module.Dual K M, conv Δ f g = conv Δ g f

/-- **twist 对称**（标准术语中的 cocommutative）：对任意 $m \in M$，
$\tau(\Delta m) = \Delta m$，其中 $\tau : M \otimes M \to M \otimes M$，
$x \otimes y \mapsto y \otimes x$（`TensorProduct.comm K M M`）。
这是 6-2 命题中 "cocommutative" 的标准含义；注意它不是 6-1 图示的余结合性
（6-1 图示的余结合性写作 `IsCoassoc`）。 -/
def IsCocommutative.{u, v} {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]
    (Δ : M →ₗ[K] TensorProduct K M M) : Prop :=
  ∀ m : M, TensorProduct.comm K M M (Δ m) = Δ m

/-- 6-1 中 $k^4 = \mathrm{Fin}\, 4 \to K$ 的标准基 `Pi.basisFun K (Fin 4)`：
`basis4 K 0, 1, 2, 3` 分别对应题面的 $a, b, c, d$。 -/
noncomputable abbrev basis4.{u} (K : Type u) [CommRing K] :
    Module.Basis (Fin 4) K (Fin 4 → K) :=
  Pi.basisFun K (Fin 4)

/-- 6-1 给定的 $k$-线性映射 $\Delta : k^4 \to k^4 \otimes_k k^4$，由基
$a = \mathrm{basis4}\, K\, 0$、$b = \mathrm{basis4}\, K\, 1$、
$c = \mathrm{basis4}\, K\, 2$、$d = \mathrm{basis4}\, K\, 3$ 上的取值
$$
a \mapsto a \otimes a + b \otimes c,\quad
b \mapsto a \otimes b + b \otimes d,\quad
c \mapsto c \otimes a + d \otimes c,\quad
d \mapsto c \otimes b + d \otimes d
$$
经 `Module.Basis.constr` 线性延拓得到；其中 `⊗ₜ[K]` 为 `TensorProduct.tmul`，
`+` 为张量积的加法。 -/
noncomputable def delta.{u} (K : Type u) [CommRing K] :
    (Fin 4 → K) →ₗ[K] TensorProduct K (Fin 4 → K) (Fin 4 → K) :=
  (basis4 K).constr K fun i : Fin 4 => match i with
    | 0 => basis4 K 0 ⊗ₜ[K] basis4 K 0 + basis4 K 1 ⊗ₜ[K] basis4 K 2
    | 1 => basis4 K 0 ⊗ₜ[K] basis4 K 1 + basis4 K 1 ⊗ₜ[K] basis4 K 3
    | 2 => basis4 K 2 ⊗ₜ[K] basis4 K 0 + basis4 K 3 ⊗ₜ[K] basis4 K 2
    | 3 => basis4 K 2 ⊗ₜ[K] basis4 K 1 + basis4 K 3 ⊗ₜ[K] basis4 K 3

end

end awesome_exams.ma111.midterm.y2024_spring.p6
