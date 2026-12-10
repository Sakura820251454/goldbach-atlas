# bmor — BMOR 族依赖指针（非独立碰壁题）

本目录**只放索引/说明**，不复制大体积行证书。BMOR 族是 2ad0eab4、7aeb 等题的上游
低窗依赖（`[8e9,1e10]` 的 AP Λ 行证书、奇偶转移、网格点/插值组装），本身是已接受的
任务族，不是新的独立碰壁题。

## 族内文件（源目录 `research_local/bmor/`）

| 文件 | 大小 | 角色 | 本档案处理 |
|---|---:|---|---|
| `Task905e59908c9f54d37df87e29.lean` | 1.1 MB | 低窗奇素数行证书 | 未复制（大件） |
| `Task905e_main.lean` | 1.7 MB | 905e 主装配 | 未复制 |
| `Taskbffb98889c11e8449d94730c.lean` | 1.3 MB | 低窗奇合数行证书 | 未复制 |
| `Taskbffb_main.lean` | 2.0 MB | bffb 主装配 | 未复制 |
| `Taskd919199b287c202e8fb43263.lean` | 1.1 MB | 低窗奇模行证书 | 未复制 |
| `Task5a10b8e4b80a2d6024199469.lean` | 0.99 MB | 低窗奇模行证书 | 未复制 |
| `Taskc1e9ee5bea81cca90ce3166c.lean` | 0.87 MB | 4∣q 行证书 | 未复制 |
| `Task53fc5fe67fa7bf4961ca015c.lean` | 0.76 MB | 族内行证书 | 未复制 |
| `Taskdda15d2a3c0302f0daf61302.lean` | 0.70 MB | 族内行证书 | 未复制 |
| `Task7aebf8488cf942446345e284.lean` | 3.7 KB | 7aeb 任务骨架 | 已收 `../7aeb/` |
| `bmor/Task337d615f8aa953b0dd273b3b.lean` | 5.1 KB | 奇偶转移（已接受） | 已收 `../7aeb/` |
| `bmor/Task6fbd0269e655c6778d9e1985.lean` | 4.9 KB | 低窗 even_layer 组装 | 已收 `../7aeb/` |
| `bmor/Taskaf95869215be0a3923f3cf44.lean` | 3.0 KB | 步长 ≤1023 插值增量 | 已收 `../7aeb/` |
| `bmor/Task23b8b816d7045706fa33f99b.lean` | 5.3 KB | 网格点组装 | 已收 `../7aeb/` |
| `bmor/Task9735a555a6e03c94a8c560af.lean` | 1.4 KB | 高窗 ψ 辅助 | 已收 `../7aeb/` |
| `bmor/Taskaed3b0d3a855f85f9952a558.lean` | 3.5 KB | 低窗 odd_small 奇偶归约 | 已收 `../7aeb/` |
| `bmor/Task0591a6...` 等小任务 | <10 KB | 族内辅助 | 未逐一复制；见源目录 |

## 为什么只做指针

- 大文件合计约 8 MB，且是**证书数据**而非可读证明；复制进档案会让仓库变成证书转储；
- 它们与 7aeb 的卡点直接相关（高窗行证书缺失），但本身不是“碰壁题”；
- 需要核对具体证书时，按上表路径回源目录读取即可。

## 结论

**非独立碰壁题**：BMOR 族是 2ad0eab4/7aeb 的低窗依赖与已验证资产。7aeb 的碰壁点
是“把行证书从 1e10 推到 1e12”，不是族内低窗证明本身。
