module

public import awesome_exams.ma102a.final.y2023_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p6

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期末 第 6 题

原题面：设 $\Sigma$ 为 $\mathbb{R}^3$ 中正则曲面，其参数方程为
$r=r(u,v),(u,v)\in D$，其中 $D$ 为 $(u,v)$ 平面上的有界闭区域。
又设 $f$ 为 $\Sigma$ 上的连续函数。试证明：存在 $\Sigma$ 上一点 $p$，使得
$\int_\Sigma f\,d\sigma=f(p)\sigma(\Sigma)$，其中 $\sigma(\Sigma)$ 为 $\Sigma$ 的面积。

形式化约定：

- $D$ 用紧致（即 $\mathbb{R}^2$ 中有界闭）且连通（`IsConnected` 含非空）、
  以及内部非空（`interior D` 非空，对应“区域”非退化）的集合表示；
- 正则参数化见 `IsRegularParam`，面积与曲面积分见 `defs.lean`；
- 命题结论为存在参数域内点映射后的曲面点 $p\in r''D$ 满足中值等式。
-/

/-- 第 6 题：第一型曲面积分的第一中值定理。 -/
abbrev p6_stmt : Prop :=
  ∀ (D : Set P2) (r : P2 → P3) (f : P3 → ℝ),
    IsCompact D → IsConnected D → (interior D).Nonempty →
    IsRegularParam r D →
    ContinuousOn f (r '' D) →
    ∃ p ∈ r '' D,
      surfaceIntegral r D f = f p * surfaceArea r D

end

end awesome_exams.ma102a.final.y2023_spring.p6
