---
name: md-to-lean
description: 'Formalize and solve exam problems from Markdown into Lean 4 (Mathlib v4.36.0) under lean/awesome_exams/ in awesome-exams-page. Use when converting a single exam problem unit (one sub-problem for choice/fill-in-blank, or one whole problem for proof/calculation) from Markdown to Lean propositions, running an isolated back-translation check (Lean -> natural language) before proving, extracting problem definitions into per-problem defs.lean, locking defs.lean and statement.lean while writing sorry-free solution.lean, and verifying with lake build.'
argument-hint: '题面 markdown 路径、推进单元题号（选择/填空为单小题如 1-1，证明/计算为整大题如 2）、可选答案 markdown 路径'
user-invocable: true
disable-model-invocation: false
---

# Markdown To Lean 4 Formalization And Solving

将本仓库中的单个试卷题目（Markdown + LaTeX）形式化为 Lean 4 命题，经**隔离线程反向翻译校验一致**后锁定定义与命题，再完成**零 `sorry`** 的正式解答与编译验证。

## When to Use

- 将某份试卷中的**单个推进单元**从 Markdown 转写为 Lean 4 命题并给出形式化证明：
  - 选择题 / 填空题 / 判断题：单道小题（如 `1-1`）；
  - 证明题 / 计算题 / 解答题：整道大题（含其全部小问，如第 `1` 题的 `1-1`、`1-2`）。
- 为当前题目抽象题面对象（矩阵、函数、集合、线性映射等）到该题独立的描述性文件 `defs.lean`。
- 对已锁定命题推进 Lean 4 证明解答，并确保通过 `cd lean && lake build` 校验。

不适用：修改或校对题面/答案 Markdown 正文；生成或编辑 Jupyter Notebook（那是 `math-md-to-sympy-notebook` / `ipynb-mcp-edit`）。

## Expected Inputs

- 题面 Markdown 路径（如 `MA107-高等代数I/MA107-2025秋-期中.md`）。
- **明确的单元范围**：
  - 选择题 / 填空题 / 判断题：具体单道小题号（如 `1-1`）；
  - 证明题 / 计算题 / 解答题：具体大题号（如 `1` 或 `2`，整道大题含其小问一起推进）。
  - 若用户只给了整份试卷未指定题号，先列出题目目录并按上述粒度选定下一个未完成单元，或请用户确认本次推进哪一题；**不要**在一轮里同时推进整份试卷。
- 可选：对应答案 Markdown 路径（如 `MA107-高等代数I/MA107-2025秋-期中-答案.md`），仅用于确认计算题最终结论与证明思路参考，命题本身以题面为准。

## Core Principles

1. **按题型切分粒度（One Problem Unit Per Pass）**：
   - **选择题、填空题、判断题**等彼此独立的小题：按**单道小题**（`p1_1/`、`p1_2/`）一道一道推进；
   - **证明题、计算题、解答题**等小问之间常有依赖的大题：按**整个大题**（`p2/`）作为一个单元推进，让同一大题的多个小问共享定义并可直接引用前一小问已证结论；
   - 每次只对一个推进单元走完「抽取描述 -> 写命题 -> 隔离反向校验 -> 锁命题 -> 写解答 -> 编译验真」闭环，确保上下文完整且不膨胀。
2. **隔离线程反向翻译门禁**：Markdown 转 Lean 命题后，必须启动一个**无原题上下文的隔离线程（独立只读子代理）**，仅看该题的 Lean 代码把命题反向翻译回自然语言，再与原题面逐项核对；未确认一致前严禁进入解答阶段。
3. **每题独立三层文件（描述性定义 / 命题陈述 / 证明解答）**：每个推进单元拥有各自独立的 `defs.lean`、`statement.lean`、`solution.lean`；抽象出的基本概念与题面给定对象（如给定矩阵的值、集合、函数）放入本题的 `defs.lean` 供引用，命题本身声明为 `Prop` 定义，与解答物理分离。
4. **解答期严格锁定**：反向翻译通过后，锁定本题的 `defs.lean` 与 `statement.lean`；解答阶段**只能推进 `solution.lean`**，禁止为了好证而修改定义或命题。
5. **零 `sorry` 底线**：禁止使用 `sorry`、`admit`、`axiom` 或任何跳过证明步骤的手段。

## Directory And Module Layout

遵守仓库根目录 `AGENTS.md` 的 Lean 命名与环境红线（路径全小写 `snake_case`、课程目录用英文索引、不含中文或连字符、每个模块段必须以字母开头）：

```text
lean/awesome_exams/
├── awesome_exams.lean                    # 手动维护顶层 import（严禁 lake new / lake init）
└── <course>/                             # 小写英文课程索引，如 ma107、ma102a、cs109
    └── <midterm|final|quiz>/             # 考试类型：midterm / final / quiz
        └── <term>/                       # 字母开头小写 snake_case，如 y2025_fall、y2024_spring（同卷多套加 _2）
            ├── p1_1/                     # 【选择题/填空题/判断题】按单道小题拆目录
            │   ├── defs.lean             #   本题描述性定义（无额外抽象对象时可省略）
            │   ├── statement.lean        #   声明 `abbrev p1_1_stmt : Prop := ...`（零 sorry）
            │   └── solution.lean         #   证明 `theorem p1_1 : p1_1_stmt := by ...`
            └── p2/                       # 【证明题/计算题/解答题】按整个大题放一起（保留小问依赖）
                ├── defs.lean             #   本大题给定矩阵/函数/集合/概念定义（零证明、零 sorry）
                ├── statement.lean        #   声明本大题全部小问 `p2_1_stmt`、`p2_2_stmt`...（或无小问时 `p2_stmt`）
                └── solution.lean         #   依次证明 `p2_1`、`p2_2`...（后问可直接引用前问已证定理）
```

- **为何学期目录加 `y` 前缀（如 `y2025_fall`）**：Lean 4 词法不允许未加引号的模块段以数字开头（`import ...midterm.2025_fall...` 会报 `expected decimal number`），统一用 `y<year>_<spring|fall>` 可在所有 `import` 与 `lake build` 命令中直接书写。
- **每题独立 `defs.lean`**：不再整卷共用单个 `defs.lean`，每个单元自成一目录（`<problem>/`），避免跨题修改已锁定文件，也让单题上下文严格收口。
- **模块命名空间隔离（强制）**：每个推进单元的 `defs.lean`、`statement.lean`、`solution.lean` 必须统一包在与路径一致的命名空间 `namespace awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem> ... end awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>` 中，避免 `p1_1`、`p1_1_stmt`、`matA`、`IsSubspace` 等名称暴露在根命名空间导致多套试卷汇聚到 `awesome_exams.lean` 时发生 `already been declared` 冲突。
- 新增模块后，在对应的聚合模块（如 `<term>.lean` / `<course>.lean` / `lean/awesome_exams.lean`）手动补齐 `public import`，确保 `lake build` 默认目标覆盖到新文件。

## Repository And Lean 4.36 Constraints

- 遵守根目录 `AGENTS.md` 的全部红线：
  - 所有 Lean/Lake 命令必须在 `lean/` 下执行（`cd lean && lake ...`），不要在仓库根生成 `.lake/`；非登录 shell 若 `lake` 不在 `PATH`，先执行 `export PATH="$HOME/.elan/bin:$PATH"`。
  - 禁止运行 `lake new`、`lake init`、`lake update`；禁止修改 `lean/lean-toolchain`（固定 `v4.36.0`）与 `lean/lakefile.toml`；禁止编辑 `README.md`。
- 对齐 `lean/lakefile.toml` 与 `lean/awesome_exams/basic.lean` 的模块写法：
  - 每个 Lean 文件使用 Lean 4.36 `module` 体系：`module`、`public import ...`，并加 `set_option linter.style.header false`（关闭 Mathlib 版权头 linter）。
  - 描述性文件与命题文件使用 `@[expose] public section`，确保下游 `solutions` 模块可以展开 `def` / `abbrev` 的定义体（否则 `module` 下普通 `public def` 对外部不透明）。
  - `relaxedAutoImplicit = false` 已开启，所有自由变量与参数必须显式声明类型；同时遵守 `weak.linter.mathlibStandardSet = true`，尽量保持零 linter 警告。

## Procedure

下文记 `<base>` 为 `awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>`（例如 `awesome_exams.ma107.midterm.y2025_fall.p1` 或 `awesome_exams.ma212.midterm.y2025_spring.p1_1`）。

### 1. Scope A Single Problem Unit

1. 按题型确定本次唯一的推进单元：
   - 选择题 / 填空题 / 判断题 -> 单道小题（如 `p1_1`）；
   - 证明题 / 计算题 / 解答题 -> 整道大题（如 `p1`，包含其全部小问 `1-1`、`1-2`...）。
2. 只读取该推进单元的题面片段（若为客观小题，连同所属大题公共题干一起读取）和可选的本题答案片段；不要把整卷其余题目与解答全量读入上下文。
3. 梳理本题涉及的：
   - 数学对象与常量（矩阵值、多项式、集合、函数、参数等）-> 归入 `<problem>/defs.lean`；
   - 精确命题断言（含全称/存在量词、参数域、边界条件、充要/蕴含方向及各小问关系）-> 归入 `<problem>/statement.lean`。

### 2. Write Descriptive Definitions (`<problem>/defs.lean`)

1. 将本题抽象出的基本概念与题面给定对象写入 `<problem>/defs.lean`（若某道极简客观小题完全不需要抽象定义，可省略 `defs.lean` 并在 `statement.lean` 直接 `public import Mathlib`）：

   ```lean
   module

   public import Mathlib

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   @[expose] public section

   /-- 第 1 题给定的系数矩阵 $A(a, b)$。 -/
   def matA (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
     !![1, 0, 1; -1, a, 1; 2, b, 1]

   /-- 第 1 题给定的右端列向量 $B$。 -/
   def vecB : Fin 3 → ℝ := ![1, 1, 0]

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

2. `defs.lean` 归属本题独立目录，只放定义/记号/结构，不放证明，绝不写 `sorry`。

### 3. Write The Proposition Statement (`<problem>/statement.lean`)

1. 新建 `<problem>/statement.lean`，将题目表述写为返回 `Prop` 的 `abbrev`（天然无需 `sorry`）；若是包含多个小问的证明/计算大题，在同一个 `statement.lean` 中按小问顺序依次声明全部命题：

   ```lean
   module

   public import awesome_exams.ma107.midterm.y2025_fall.p1.defs

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   @[expose] public section

   /-- 第 1(i) 题命题：讨论参数 $a, b$ 取何值时方程组 $AX = B$ 有解。 -/
   abbrev p1_1_stmt : Prop :=
     ∀ a b : ℝ, (∃ x : Fin 3 → ℝ, Matrix.mulVec (matA a b) x = vecB) ↔ a + 2 * b ≠ 0

   /-- 第 1(ii) 题命题：在有解的情况下，给出方程组的唯一解。 -/
   abbrev p1_2_stmt : Prop :=
     ∀ a b : ℝ, a + 2 * b ≠ 0 → ...

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

2. 对于**计算题 / 讨论题 / 选择填空题**：把明确结论写进命题（如精确值、充要条件、完整解集、正确选项断言等），避免退化成平凡的 `∃ ans, ...`。
3. 立即编译类型检查定义与命题本身：

   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean && lake build <base>.statement
   ```

   确保零错误、零 `sorry` 后再进入下一步。

### 4. Isolated Back-Translation Equivalence Gate (Mandatory)

**此步不可跳过，未通过前禁止进入第 5 步解答阶段。**

1. 启动一个**全新、隔离上下文的只读线程/子代理**（例如 `invoke_subagent` 的 `research` 角色；其他客户端启动独立只读 subagent）。
2. **输入隔离原则**：只把本题的 `<problem>/defs.lean`（若有）与 `<problem>/statement.lean` 路径或代码交给该隔离线程，**严禁把原始 Markdown 题面、答案或你的解释传给它**，避免先入为主。
3. 要求隔离线程完成以下输出：
   - 仅依据 Lean 代码，将命题（含大题下的全部小问）完整、直白地反向翻译成自然语言数学题面（包含所有量词、变量数域/类型、前提条件、结论与逻辑方向）；
   - 主动排查潜在的形式化陷阱（如 `ℕ` 截断减法、实数除以 `0` 返回 `0`、空集合/空类型导致前提恒假、边界开闭错误、过度强/弱的假设、平凡成立的 `∃` 结论）。
4. 拿到隔离线程的反向翻译后，由主流程将其与**原始 Markdown 题面**逐项比对：
   - 数域、维度、区间开闭、边界条件是否完全一致？
   - 大题公共题干的约束是否完整保留，各小问之间的前提衔接是否准确？
   - 逻辑方向（`→` vs `↔`）与量词顺序（`∀ ∃` vs `∃ ∀`）是否一致？
   - 是否存在隔离线程指出的退化或歧义？
5. **门禁判定**：
   - 若发现任何偏差或歧义：修改 `<problem>/defs.lean` 或 `<problem>/statement.lean`，重新 `lake build <base>.statement`，并**重新起一个新的隔离线程做反向翻译**，直到完全一致；
   - 确认语义完全一致后，显式记录“命题已校验一致并锁定”，进入第 5 步。

### 5. Lock `defs.lean` & `statement.lean`, Then Prove In `solution.lean`

1. **锁定边界**：从这一步起，`<problem>/defs.lean` 与 `<problem>/statement.lean` **严格只读锁定**；只允许创建和修改 `<problem>/solution.lean`。
2. 创建 `<problem>/solution.lean`，直接以锁定的命题作为定理类型（多小问大题按序证明，后一小问可直接引用前一小问已证定理）：

   ```lean
   module

   public import awesome_exams.ma107.midterm.y2025_fall.p1.statement

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   public section

   theorem p1_1 : p1_1_stmt := by
     ...

   theorem p1_2 : p1_2_stmt := by
     ...

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

3. 证明约束：
   - 复杂证明可拆分为 `private lemma` 逐步推进，保证每步清晰可读；
   - **禁止**引入 `sorry`、`admit`、`axiom`、自定义公理或跳过步骤；也禁止用 `native_decide` 替代应有的数学证明；
   - 若证明中确实发现已锁定命题本身有数学错误或建模不可证缺陷，**严禁悄悄修改** `defs.lean` / `statement.lean`：必须先暂停并向用户说明原因，回到第 2–4 步修改并**重新通过隔离线程反向翻译校验**后，再重新锁定并继续证明。

### 6. Register Imports And Verify Cleanly

1. 将 `<base>.solution` 加入对应的聚合模块（并确保被 `lean/awesome_exams.lean` 间接或直接 `public import`）。
2. 在 `lean/` 下编译验证当前模块与全库：

   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean && lake build <base>.solution
   cd lean && lake build
   ```

3. 严格检查以下四项：
   - 编译退出码为 `0`，无报错、无 `declaration uses 'sorry'` 警告；
   - `<problem>/defs.lean`、`statement.lean`、`solution.lean` 均不含 `sorry` / `admit` / `axiom`；
   - 用临时检查确认最终定理 `#print axioms` 仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），确认后移出临时命令以保持构建输出整洁；
   - 核对解答阶段未改动已锁定的 `defs.lean` 与 `statement.lean`。
4. 若当前题目因数学难点暂时无法在零 `sorry` 下证完，如实向用户汇报卡点、已完成引理与尝试路径，**绝不以带 `sorry` 的代码作为完成交付**。

## Completion Checklist

- 本次仅推进单个合规单元（选择/填空/判断为单道小题，证明/计算/解答为整道大题），未混入无关题目。
- 路径符合 `awesome_exams/<course>/<midterm|final|quiz>/<term>/<problem>/{defs,statement,solution}.lean`（全小写 `snake_case`，学期带字母前缀如 `y2025_fall`），且三份文件均包在对应的 `namespace awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>` 内。
- 题面抽象出的基本概念已放入本题独立的 `defs.lean`（描述性文件），与命题、解答分离。
- `statement.lean` 以 `abbrev ..._stmt : Prop` 声明并通过 `lake build` 类型检查。
- 已启动无原题上下文的隔离线程完成 Lean -> 自然语言反向翻译，并与原始 Markdown 题面逐项比对确认一致。
- 解答阶段严格锁定了 `defs.lean` 与 `statement.lean`，仅推进了 `solution.lean`。
- 全部文件零 `sorry`、零 `admit`、零自定义 `axiom`，仅依赖标准公理。
- 已在 `lean/` 下运行 `lake build <base>.solution` 与 `lake build` 全部通过，且未修改 `README.md`、`lean-toolchain`、`lakefile.toml` 或在仓库根生成 `.lake/`。

## Example Requests

- 把 `MA212-概率论与数理统计/midterm/MA212-2025春-期中.md` 的选择题 `1-1` 形式化到 Lean 并完成解答（目录 `ma212/midterm/y2025_spring/p1_1/`）。
- 把 `MA107-高等代数I/MA107-2025秋-期中.md` 的第 `1` 大题（含 `(i)`、`(ii)` 两小问）整体放入 `ma107/midterm/y2025_fall/p1/`，走隔离反向翻译确认后锁命题并写出无 `sorry` 解答。
- 把 `MA102a-数学分析II/midterm/MA102a-2025春-期中.md` 的第 `7` 题证明大题建立 `defs.lean`、`statement.lean`，校验一致后完成 `solution.lean`。
