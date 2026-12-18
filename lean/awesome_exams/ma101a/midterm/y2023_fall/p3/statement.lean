module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p3

open scoped Topology

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 3 题（证明题：迭代数列无界）

原题面：设 $f(x)$ 是定义在 $(-\infty,\infty)$ 上的连续函数，且 $f(x)>x$ 对任意
实数 $x$ 成立；设 $a$ 是一个实数，定义数列 $\{a_n\}$ 如下：
$a_1=a,\ a_{n+1}=f(a_n)\ (n\ge1)$。证明：数列 $\{a_n\}$ 无界。

形式化约定：
- `Continuous f` 表示 $f:\mathbb{R}\to\mathbb{R}$ 在 $\mathbb{R}$ 上连续；
- 条件 $f(x)>x$ 写作 `∀ x : ℝ, x < f x`；
- 为避免 `Function.iterate` 的指标偏移歧义，数列用显式函数 `u : ℕ → ℝ` 表示，
  并以 `u 0 = a`、`u (n + 1) = f (u n)` 刻画 $a_1=a$、$a_{n+1}=f(a_n)$；
  这里 `u n` 对应题面的 $a_{n+1}$（整体下标平移 $1$），不改变无界性；
- 结论“数列 $\{a_n\}$ 无界”形式化为 `¬ BddAbove (Set.range u)`，即数列的值域
  没有上界；由于 $f(x)>x$ 保证 $u(n+1)=f(u(n))>u(n)$，$\{u(n)\}$ 严格递增，
  故“无上界”与通常意义下的“无界”等价。
-/

/-- 第 3 题命题：若 $f:\mathbb{R}\to\mathbb{R}$ 连续且对一切实数 $x$ 有 $f(x)>x$，
则对任意实数 $a$，满足 $u_0=a$、$u_{n+1}=f(u_n)$ 的数列 $\{u_n\}$ 无上界，
即 `¬ BddAbove (Set.range u)`。 -/
abbrev p3_stmt : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → (∀ x : ℝ, x < f x) →
    ∀ (a : ℝ) (u : ℕ → ℝ), u 0 = a → (∀ n : ℕ, u (n + 1) = f (u n)) →
      ¬ BddAbove (Set.range u)

end

end awesome_exams.ma101a.midterm.y2023_fall.p3
