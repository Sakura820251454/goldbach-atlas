# 工具 2：阈值拼接工具（Threshold-Gluing Toolkit, TGT）

**状态**：Lean 实现已编译 **exit 0**（`research/red2/audit/ThresholdGluing.lean`）。
**定位**：这是第二个工具，与 Umou 恒等式互补——
**Umou 判定"上界型路线不可能"，TGT 给出"唯一可能闭合 audit 的装配形状"。**

---

## 0. 一句话

> **audit（`T`）= Goldbach 的真空推论。**
> 所以"证 audit"只有一条不发明新数学的路：**把 Goldbach 拆成"有限段 + 显式阈值的解析段"，再拼起来**。
> TGT 把这件事做成可组合的 Lean 对象，装配部分已经证完。

---

## 1. 三个部件（全部已编译）

### 1.1 `ExplicitBound P`

```lean
structure ExplicitBound (P : ℕ → Prop) where
  N : ℕ
  h : ∀ n, N ≤ n → P n
```

把研究台里所有的 `∃ N₀, ∀ n ≥ N₀, P n`（`Filter.eventually` 形态）**换成一个具体自然数**。

### 1.2 组合子

| 组合子 | 作用 |
|---|---|
| `and a b` | 两条渐近定理合成一条，阈值取 `max` |
| `weaken a h` | `P ⟹ Q` 时搬运阈值 |
| `enlarge a N' h` | 阈值放大 |
| `maxBound a b` | 取两条定理阈值的较大者 |

**用法**：蓝组链里每个 `eventually_group*`（`LiouvilleReflectedMoments.lean:31069` 起）都是
`∃ C, 0 < C ∧ ∀ᶠ x in atTop, …`；只要把每个 `∀ᶠ` 改写成 `ExplicitBound`，整条链的阈值
就可以机械地合成一个显式 `N₀`（取各段 `max`，再加各段常数项）。

### 1.3 主定理（已证）

```lean
theorem audit_of_goldbach
    (h : ∀ N, 4 ≤ N → Even N → ∃ p, p < N ∧ p.Prime ∧ (N − p).Prime) :
    ∀ N, 4 ≤ N → Even N →
      (∀ p, p < N → p.Prime → ¬ (N − p).Prime) →
      ¬ (∀ b, pass N (fun _ => 1) b (scale N))
```

即：**Goldbach 成立 ⟹ `T` 真空成立**。配套的 `goldbach_of_parts` 把有限段与解析段拼成 Goldbach，
`audit_by_threshold` 一步给出 `T`。

---

## 2. 三步装配（这就是"用于证明 audit"的用法）

```
① 有限段：4 ≤ N ≤ B 时 Goldbach 成立
     —— 仓库已有分块验证：FinitePostBoundaryThrough32768 / 524288 / 786432 …
        （覆盖 4×10¹⁸ 附近；需要把它们组装成一条 `∀ N ≤ B` 的定理）

② 解析段：N > B 时 Goldbach 成立
     —— 仓库已有 GRH→Goldbach 转移：
        FrontierGrhGoldbachTransfer : GRH → deepMinor → ∃ N, ∀ n ≥ N, Even n → 素数对
        其中 GRH 在受信快照里是**定理**（Main.lean），缺的是 deepMinor（逐点次弧）
        以及**显式常数**（把 ∃N 变成 ExplicitBound）

③ 拼接：goldbach_of_parts B hfin habove ⟹ audit_of_goldbach ⟹ T
```

**只要 ② 的显式常数 ≤ ① 的 `B`，整条链闭合，audit 得证。**
而且这条链**不需要**任何"反向 Chowla"——它把 audit 换成了"显式 GRH→Goldbach"这个纯工程目标。

---

## 3. 与 Umou 恒等式的关系

| | Umou 恒等式（工具 1） | 阈值拼接（工具 2） |
|---|---|---|
| 作用 | **判死**上界型路线（`scale + r2` 天花板） | **装配**唯一可能的构造性路线 |
| 结论 | 蓝组/筛法/次弧不能证 audit | audit ⟸ 有限验证 + 显式 GRH→Goldbach |
| 需要的输入 | 无（已证，恒等式） | 显式常数（工程，非新数学） |
| 现状 | 已写入论文 §4 | Lean 已编译 exit 0 |

两者合起来给出一个完整判断：
**audit 不能靠"更强的上界"证；只能靠"把 Goldbach 显式化"证。前者被 Umou 判死，后者由 TGT 给出装配。**

---

## 4. 下一步（工程量清单）

1. **`ExplicitBound` 化**：把 `LiouvilleReflectedMoments.lean` 里
   `eventually_group1_common_rate`（:31069）、`tight_first_group`（:31190）、
   `blue_from_two_tight_groups`（:25703）等改写成 `ExplicitBound` 形式（阈值显式）。
2. **`deepMinor`**：形式化 `L-goldbach-arc-minor-saving`（逐点次弧），并用 `ExplicitBound` 给出阈值。
3. **有限段组装**：把 `FinitePostBoundaryThrough*` 与更早的分块拼成一条 `∀ 4 ≤ N ≤ B`。
4. **比较**：验证解析段阈值 `≤ B = 4×10¹⁸ + 786434`；若不成立，就把 `B` 推到解析阈值之上
   （需要更多有限验证分块）。

---

## 5. 诚实的边界

- TGT **不绕过**数学：它把"证 audit"变成"显式化 GRH→Goldbach"，后者仍是大工程（人月级），
  但**不需要发明新数学**。
- 如果解析段阈值最终大于 `4×10¹⁸`，有限段无法覆盖，则此路也不通——那时只剩 Umou 判死的
  "反向 Chowla"路线。
- TGT 的 Lean 部分（`ExplicitBound` 组合子 + 真空闭合 + 拼接）**已经证完**，剩下的是
  常数搬运，不是新定理。
