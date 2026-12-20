module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p12

@[expose] public section

/-!
# MA117 2019 秋 期末 第 12 题

题面：设 $g$ 在包含原点的某个开区间上处处可微，且满足：
(i) 对任意实数 $x,y$ 且 $x+y$ 在 $g$ 的定义域中，
$$g(x+y)=\frac{g(x)+g(y)}{1-g(x)g(y)};$$
(ii) $\lim_{h\to0}g(h)=0$；
(iii) $\lim_{h\to0}\frac{g(h)}{h}=1$。
求 $g(x)$。结论为 $g(x)=\tan x$（在定义域上）。

形式化约定（局部定义域）：
- 用开凸集 `I : Set ℝ` 表示“包含原点的开区间”：
  `IsOpen I`、`0 ∈ I`、`Convex ℝ I`；
- `g : ℝ → ℝ` 为总函数，题目条件只在 `I` 上限制；
  `FunctionalEquationOn g I` 表达 (i) 且要求分母 $1-g(x)g(y)\ne0$；
- (ii) 用 `Tendsto g (𝓝[≠] 0) (𝓝 0)`（在 `DifferentiableOn` 条件下与 `𝓝 0` 等价，
  从而 $g(0)=0$）；
- (iii) 用 `Tendsto (fun h => g h / h) (𝓝[≠] 0) (𝓝 1)`
  （$h=0$ 处无定义，故用删心邻域）；
- 结论为对所有 $x\in I$，$g(x)=\tan x$。

推导思路（供参考）：对固定 $x\in I$，利用 (i) 及 (ii)(iii) 计算差商
$$\frac{g(x+h)-g(x)}{h}
=\frac{g(h)}{h}\cdot\frac{1+g(x)^2}{1-g(x)g(h)}
\longrightarrow 1+g(x)^2,$$
故 $g'(x)=1+g(x)^2$。于是 $\arctan(g(x))-x$ 的导数为 $0$，
在凸区间 $I$ 上为常数；由 $g(0)=0$ 该常数为 $0$，得
$\arctan(g(x))=x$，再用 $\tan(\arctan y)=y$ 得 $g(x)=\tan x$。
注意满足题设的 $I$ 必然落在 $(-\pi/2,\pi/2)$ 内（否则由结论会矛盾）。
-/

/-- 函数方程 (i) 在定义域 `I` 上的限制：
对所有 $x,y\in I$ 且 $x+y\in I$，分母非零且加法公式成立。 -/
def FunctionalEquationOn (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I →
    1 - g x * g y ≠ 0 ∧
      g (x + y) = (g x + g y) / (1 - g x * g y)

end

end awesome_exams.ma117.final.y2019_fall.p12
