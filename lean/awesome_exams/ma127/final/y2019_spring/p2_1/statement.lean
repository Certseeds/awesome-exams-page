module

public import awesome_exams.ma127.final.y2019_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_1

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-1

原题面：下列级数中哪一个发散？
- (A) $\sum_{n=1}^{\infty}\dfrac{n^2}{2^n}$；
- (B) $\sum_{n=1}^{\infty}\dfrac{1}{n^{1+1/n}}$；
- (C) $\sum_{n=1}^{\infty}\dfrac{(-1)^n\ln n}{\sqrt n}$；
- (D) $\sum_{n=1}^{\infty}\dfrac{(-1)^n(3+(-1)^n\cdot2)^n}{6^n}$。

答案：**(B)**。

分析：
- (A) 比值判别法收敛；
- (B) $n^{1+1/n}=n\cdot n^{1/n}\sim n$，通项与 $1/n$ 同阶，发散；
- (C) 交错级数，$\ln n/\sqrt n$ 最终单调趋于 $0$，收敛；
- (D) 偶数项为 $(5/6)^{2k}$、奇数项为 $-1/6^{2k+1}$，绝对收敛。

形式化约定：
- 四个通项定义在 `defs.lean` 中，级数从 $n=1$ 起用
  `fun n : ℕ => term (n + 1)` 表示；
- 级数“收敛”按通常部分和极限语义，用
  `Converges s := Summable s (SummationFilter.conditional ℕ)` 表示
  （Mathlib 默认 `Summable` 对实数列等价于无条件/绝对可和，不适用于
  条件收敛的选项 (C)）；
- 命题断言 (A)(C)(D) 均按部分和收敛而 (B) 不收敛，即唯一正确选项为 (B)。
-/

/-- 第 2-1 题（正确选项 B）：(A)(C)(D) 收敛，(B) 发散。 -/
abbrev p2_1_stmt : Prop :=
  Converges (fun n : ℕ => termA (n + 1)) ∧
  ¬ Converges (fun n : ℕ => termB (n + 1)) ∧
  Converges (fun n : ℕ => termC (n + 1)) ∧
  Converges (fun n : ℕ => termD (n + 1))

end

end awesome_exams.ma127.final.y2019_spring.p2_1
