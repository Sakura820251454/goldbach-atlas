# proofmesh — 安全说明（配置未收录）

源目录 `D:\AIproject\goldbach\research_local\proofmesh\` 只有两个文件：

- `token`（46 B）：**明文凭据，未复制、未读取内容**；
- `meta.json`（3.9 KB）：含 `token_path` 与 member_id 等敏感配置，**未复制**。

因此本目录没有配置副本，只保留这条安全记录。公开层面的信息仅有：平台 backend 为
`lean`（2.12.0），角色 `prover`，tier 分类 `U`；这些信息不涉及凭据。

如需恢复 proofmesh 客户端，请回到源目录使用原始 `meta.json` 与 `token`，不要把
它们复制进任何 git 仓库。
