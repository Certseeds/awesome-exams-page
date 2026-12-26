module

public import awesome_exams.ma103.midterm.y2022_fall.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p3

@[expose] public section

/-!
# 第三大题（音响信号与噪声线性方程组）

原题：两个扬声器音量 `s₁, s₂` 与噪声 `n`，
3 个麦克风读数为 `m₁ = 35, m₂ = 20, m₃ = 25`，已知 `S₁` 音量 `s₁ = 20 dB`，
传递系数矩阵见 `matH`（`0.875 = 7/8` 等精确分数表示）。
按标准线性模型约定（矩阵行对应麦克风，读数向量 = `H` 乘声源向量 `[s1, s2, n]ᵀ`），
求 `s₂` 与 `n`。矩阵 `H` 的行列式为 `-1/64 ≠ 0`，方程组有唯一解 `s₂ = 20, n = 10`。
-/

/-- 第三大题：已知 `s₁ = 20` 与读数 `(35, 20, 25)` 时，解唯一为 `s₂ = 20 ∧ n = 10`。 -/
abbrev p3_stmt : Prop :=
  ∀ s2 n : ℝ, Matrix.mulVec matH ![20, s2, n] = ![35, 20, 25] ↔ s2 = 20 ∧ n = 10

end

end awesome_exams.ma103.midterm.y2022_fall.p3
