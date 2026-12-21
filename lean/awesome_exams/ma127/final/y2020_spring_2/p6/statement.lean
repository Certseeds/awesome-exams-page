module

public import awesome_exams.ma127.final.y2020_spring_2.p6.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p6

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）6（证明题）

原题面：数列 $\{a_n\}$ 定义为
$a_{2k-1}=\frac1k,\ a_{2k}=-\frac1{k+2}$（$k$ 为任意正整数）。
判断级数 $\sum_{n=1}^{\infty}a_n$ 收敛还是发散并证明。

结论：收敛，且和为 $\frac32$。

证明思路：相邻两项配对
$$a_{2k-1}+a_{2k}=\frac1k-\frac1{k+2}
=\frac{2}{k(k+2)},$$
故偶数项部分和
$$\sum_{k=1}^{K}\left(\frac1k-\frac1{k+2}\right)
=1+\frac12-\frac1{K+1}-\frac1{K+2}\longrightarrow\frac32.$$
又奇数项部分和等于偶数项部分和加 $a_{2K+1}=\frac1{K+1}\to0$，
故整个级数收敛于 $\frac32$。

本命题用自然顺序部分和极限断言级数收敛且其和为 $\frac32$。
（Mathlib 默认 `Summable` / `∑'` 为无条件求和；本数列仅条件收敛，
故采用 `Filter.Tendsto` 刻画通常的部分和极限。） -/

/-- 第 6 题：级数 $\sum_{n=1}^{\infty}a_n$ 按自然顺序的部分和收敛于 $\frac32$。 -/
abbrev p6_stmt : Prop :=
  Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, seqA6 n) Filter.atTop
    (nhds ((3 : ℝ) / 2))

end

end awesome_exams.ma127.final.y2020_spring_2.p6
