module

public import awesome_exams.ma127.midterm.y2019_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_1

@[expose] public section

/-!
# MA127 2019 春 期中 选择题 2-1

原题面：设 $\vec a,\vec b$ 为两个非零正交向量，下列哪项必真？
- (A) $|\vec a+\vec b|=|\vec a|+|\vec b|$；
- (B) $|\vec a-\vec b|=|\vec a|-|\vec b|$；
- (C) $|\vec a+\vec b|=|\vec a-\vec b|$；
- (D) $\vec a+\vec b=\vec a-\vec b$。

答案：**(C)**。由 $\vec a\cdot\vec b=0$，
$|\vec a\pm\vec b|^2=|\vec a|^2+|\vec b|^2$，故两者相等。
（(A)(B)(D) 均不恒成立，例如 $\vec a=(1,0,0)$、$\vec b=(0,1,0)$。）

形式化约定：
- 命题采用选项 (C) 的平方形式，并保留非零正交前提；
  内积与长度平方见 `defs.lean`。
-/

/-- 第 2-1 题（正确选项 C）：非零正交向量的和与差的长度平方相等。 -/
abbrev p2_1_stmt : Prop :=
  ∀ a b : Fin 3 → ℝ,
    a ≠ 0 → b ≠ 0 → dot3 a b = 0 →
    normSq3 (fun i : Fin 3 => a i + b i) =
      normSq3 (fun i : Fin 3 => a i - b i)

end

end awesome_exams.ma127.midterm.y2019_spring.p2_1
