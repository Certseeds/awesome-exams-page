---
name: ipynb-mcp-edit
description: 'Edit .ipynb Jupyter Notebook files through the local jupyter MCP server (cursor-notebook-mcp, streamable-http at http://127.0.0.1:32942/mcp) instead of editing raw JSON or whole-file overwrite. Use when creating, reading, adding/editing/deleting/moving/merging/splitting cells, changing cell types, clearing outputs, exporting, validating or searching a notebook under awesome-exams-page, including when the notebook is large and cell-level edits are safer than rewriting the file. Always pace calls: put a short sleep between consecutive MCP operations and never fire high-frequency continuous writes.'
argument-hint: '目标 notebook 路径（相对 awesome-exams-page，形如 jupyter/MA101a-数学分析I/xxx.ipynb），以及要做的编辑动作'
user-invocable: true
disable-model-invocation: false
---

# Edit Notebooks Through The jupyter MCP

本仓库的 `.ipynb` 一律通过本地 **jupyter MCP** 编辑，不要用文本编辑器整文件重写 notebook JSON。

## When to Use

- 需要新增 / 修改 / 删除 / 移动 / 合并 / 拆分 notebook 单元时。
- 需要清空输出、改 cell type、导出、校验 notebook 时。
- notebook 较大或结构复杂，整文件覆盖风险高时。
- 用 `math-md-to-sympy-notebook` 生成 notebook 之后，需要按单元做局部修补时。

不适用：改题面/答案 markdown（那用 read + edit）；只做内容审查（那用 `math-md-ipynb-review`）。

## Server Facts

- 服务名在 `.mcp.json` / `.claude/settings.json` 中为 `jupyter`。
- 地址：`http://127.0.0.1:32942/mcp`，transport 为 `streamable-http`。
- 版本：cursor-notebook-mcp 0.3.1，底层 FastMCP。
- 启动命令（在 `awesome-exams-page/` 下）：

  ```bash
  pnpm jupyter:mcp
  ```

- 启动后 `Allowed Roots` 为 `awesome-exams-page` 根目录，因此 notebook 路径要带子目录，相对路径形如：

  ```text
  jupyter/editor.ipynb
  jupyter/MA101a-数学分析I/CS109-2023春-期末.ipynb
  ```

  直接写 `editor.ipynb` 会报 `No such file or directory`。
- 日志：`~/.cursor_notebook_mcp/server.log`。
- Claude Code 中工具名为 `mcp__jupyter__notebook_*`。

## 核心约束：操作间必须留间隔

该 MCP 是单进程串行处理 notebook 文件 I/O 的服务。**禁止连续高频调用**，尤其是写操作。规则：

1. 任何**写操作**（`create` / `add_cell` / `edit_cell` / `delete_cell` / `move_cell` / `merge_cells` / `split_cell` / `change_cell_type` / `duplicate_cell` / `rename` / `delete` / `edit_metadata` / `edit_cell_metadata` / `clear_*` / `bulk_add_cells`）之间，**至少 sleep 0.3–0.5 秒**：

   ```bash
   sleep 0.5
   ```

2. `notebook_bulk_add_cells`、批量清输出等重操作前后 **sleep 1 秒**。
3. **绝不并发写同一个 notebook**；需要改多个 notebook 时，逐个文件串行处理。
4. 只读操作（`read` / `read_cell` / `get_info` / `get_cell_count` / `get_outline` / `search` / `read_metadata` / `read_cell_output`）可以连发，但连续多次时也建议每 3–5 次插入一次 `sleep 0.2`，让服务缓冲。
5. 写完一个单元后不要立刻无脑连续改下一个；先 sleep，再看结果，再决定下一步。

> 实测参考：顺序只读调用约 10ms/次，不会失败；但写操作是文件级读改写，连续高频或并发是数据损坏的主要风险来源，间隔是硬要求。

## Procedure

### 1. 确认服务在线

先探测，不要盲目调用：

```bash
curl -sS -D - -m 5 -X POST http://127.0.0.1:32942/mcp \
  -H 'Content-Type: application/json' \
  -H 'Accept: application/json, text/event-stream' \
  -d '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"probe","version":"0.1"}}}'
```

返回 `mcp-session-id` 和 `serverInfo.name = notebook_mcp` 即在线。若连不上，在 `awesome-exams-page/` 下后台启动：

```bash
pnpm jupyter:mcp
```

等日志出现 `Uvicorn running on http://127.0.0.1:32942` 再继续。

### 2. 先读结构与路径上下文

1. 调 `notebook_get_server_path_context`，确认 `allowed_roots` 与路径拼接方式。
2. 调 `notebook_get_info` / `notebook_get_outline` 拿到 cell 数量、类型顺序、nbformat。
3. 需要具体内容再 `notebook_read_cell` / `notebook_read`，避免一开始整本读出来。
4. 两个只读调用之间可间隔 `sleep 0.2`。

### 3. 按单元编辑（不要整文件覆盖）

1. 插入新单元：`notebook_add_cell`，明确 `cell_type`、`source`、`insert_after_index`（`-1` 表示插到开头）。
2. 修改已有单元：`notebook_edit_cell`，只改目标 `cell_index`。
3. 删除：`notebook_delete_cell`；移动：`notebook_move_cell`；改类型：`notebook_change_cell_type`。
4. 每个写操作后 `sleep 0.5`，再读回该单元确认落盘：

   ```text
   notebook_edit_cell -> sleep 0.5 -> notebook_read_cell（校验）
   ```

5. 不熟悉的 notebook 先 `notebook_read` 一次建立基线，但写入仍走 cell-level 工具。

### 4. 批量操作要降速

- 需要连续插入多个单元时，优先用 `notebook_bulk_add_cells` 一次完成，而不是 N 次 `notebook_add_cell` 连发。
- 若必须循环，每轮之间 `sleep 0.5`，并每 5 轮插入一次 `sleep 1`。
- 循环中途任何一次 `isError: true` 立即停止，先 `notebook_get_info` 检查文件是否仍有效，再决定是否继续。

### 5. 收尾必做

1. `notebook_validate` 校验 JSON / nbformat 完整性。
2. `notebook_get_info` 复核 cell 数、nbformat、metadata 是否符合预期。
3. 如本次只做内容编辑，确认没有引入多余输出；需要清理时用 `notebook_clear_all_outputs`（重操作，前后 sleep 1s）。
4. 涉及执行结果时用 `notebook_read_cell_output` 抽查，不要凭印象。

## Repository Constraints

- 不编辑 `README.md`。
- 不借编辑 notebook 之名重写题面或答案的 markdown 内容；内容性问题按 `AGENTS.md` 的 LaTeX/markdown 规范做最小修复。
- 只改课程源目录里的 notebook，不手工维护 `jupyter/` 下由构建脚本生成的镜像。
- 不通过脚本批量"校对"内容；校对由模型逐题完成，MCP 只负责文件层操作。
- notebook 内公式仍须遵守：不用 `\boldsymbol`、`\tag{}`、`\text{中文}`，`$$` 之间不留空行（详见 `AGENTS.md`）。

## 工具速查（29 个）

| 分类 | 工具 |
|---|---|
| 生命周期 | `notebook_create` `notebook_delete` `notebook_rename` |
| 读取 | `notebook_read` `notebook_read_cell` `notebook_read_metadata` `notebook_read_cell_metadata` `notebook_read_cell_output` `notebook_get_info` `notebook_get_cell_count` `notebook_get_outline` `notebook_get_server_path_context` |
| 单元写 | `notebook_add_cell` `notebook_bulk_add_cells` `notebook_edit_cell` `notebook_delete_cell` `notebook_move_cell` `notebook_duplicate_cell` `notebook_split_cell` `notebook_merge_cells` `notebook_change_cell_type` `notebook_edit_cell_output` |
| 元数据 | `notebook_edit_metadata` `notebook_edit_cell_metadata` |
| 清理 | `notebook_clear_cell_outputs` `notebook_clear_all_outputs` |
| 校验/导出/搜索 | `notebook_validate` `notebook_export` `notebook_search` |

## Completion Checklist

- 服务在线，路径带正确子目录（`jupyter/...`）。
- 所有写操作之间至少 `sleep 0.3–0.5`，批量/重操作 `sleep 1`。
- 没有并发写同一 notebook，没有连续高频写操作。
- 每处写入都已读回对应单元确认。
- 结束时已 `notebook_validate` + `notebook_get_info` 复核。
- 未改动无关文件，未编辑 `README.md`。

## Example Requests

- 在 `jupyter/MA101a-数学分析I/xxx.ipynb` 第 3 个单元后插入一段 SymPy 校验代码。
- 把这本 notebook 的第 5–7 个单元合并，并清掉所有输出后再提交。
- 读一下这本 notebook 的 outline，然后把所有 `markdown` 标题单元统一调整顺序。
- 新建一本 notebook 并批量加入题目、代码、答案三类单元，注意每步之间留间隔。
