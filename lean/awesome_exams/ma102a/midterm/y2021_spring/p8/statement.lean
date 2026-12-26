module

public import awesome_exams.ma102a.midterm.y2021_spring.p8.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p8

@[expose] public section

/-!
# MA102a 2021 春 期中 第 8 题

题面核对：球面 $S=\{x\in\mathbb{R}^n\mid x_1^2+\dots+x_n^2=a^2\}$ 的半径参数即条件
$0<a<+\infty$ 中的 $a$（原题面 $a_n^2$ 的下标为笔误），由 `sphereN n a` 表示。
其中 $n$ 为空间维数（题面“$n$ 维 Euclid 空间”默认 $n\ge1$，故加 `0 < n` 排除 $n=0$
时球面为空集的退化情形），$a>0$。函数 $f$ 为 $S$ 上的连续函数，用 `ContinuousOn f S` 表示。
-/

/-- 第 8-1 题：在球面 $S_n(a)$（$n\ge1$，$a>0$）上连续的函数 $f$ 在 $S$ 上
分别取得最大值 $M=f(x_M)$ 与最小值 $m=f(x_m)$。 -/
abbrev p8_1_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (a : ℝ), 0 < a →
    ∀ (f : (Fin n → ℝ) → ℝ), ContinuousOn f (sphereN n a) →
      ∃ xM ∈ sphereN n a, ∃ xm ∈ sphereN n a,
        (∀ x ∈ sphereN n a, f x ≤ f xM) ∧
        (∀ x ∈ sphereN n a, f xm ≤ f x)

/-- 第 8-2 题：当 $n=2$ 时，若 $f$ 在 $S_2(a)$ 上连续，且最大值 $M=f(x_M)$ 严格大于
最小值 $m=f(x_m)$，则对任意 $\eta\in(m,M)$，存在 $S_2(a)$ 中两个互异的点 $p,q$
使得 $f(p)=f(q)=\eta$。 -/
abbrev p8_2_stmt : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ (f : (Fin 2 → ℝ) → ℝ), ContinuousOn f (sphereN 2 a) →
    ∀ (xM xm : Fin 2 → ℝ), xM ∈ sphereN 2 a → xm ∈ sphereN 2 a →
      (∀ x ∈ sphereN 2 a, f x ≤ f xM) →
      (∀ x ∈ sphereN 2 a, f xm ≤ f x) →
      f xm < f xM →
      ∀ η ∈ Set.Ioo (f xm) (f xM),
        ∃ p ∈ sphereN 2 a, ∃ q ∈ sphereN 2 a,
          p ≠ q ∧ f p = η ∧ f q = η

/-- 第 8 题总命题：8-1 与 8-2 的合取。 -/
abbrev p8_stmt : Prop := p8_1_stmt ∧ p8_2_stmt

end

end awesome_exams.ma102a.midterm.y2021_spring.p8
