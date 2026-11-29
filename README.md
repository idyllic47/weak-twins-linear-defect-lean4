# A Linear Defect for Weak Twins in Permutations

**idyllic47 · November 29, 2026**  
[Preliminary paper (PDF)](paper/weak_twins.pdf) · [LaTeX source](paper/weak_twins.tex) · [Lean library](WeakTwins.lean) · [Verification scripts](scripts/) · [Repository URL](https://github.com/idyllic47/weak-twins-linear-defect-lean4)

Weak twins are two disjoint subsequences of a permutation that rise and fall together at each step. Let $wt(n)$ be the length of the longest weak twins guaranteed in every permutation of length $n$, counting one subsequence. For $A=3^{2^{1024}-1}$ and **every** $n\ge6A$, some layered permutation satisfies

$$
wt(n)\;\le\;wt(\pi)\;<\;\left(\frac12-\frac{1}{131072A}\right)n.
$$

Thus even an optimal pair can leave a fixed positive fraction uncovered. This disproves the asymptotic half-covering conjecture suggested in §4 of the 2021 paper. The coefficient is explicit and extremely small. [Dudek, Grytczuk and Ruciński](https://math.colgate.edu/~integers/graham10/graham10.pdf)

### Lean-verified results

All names below belong to the namespace `WeakTwins`. The root module imports both proof files.

| Result | Main declarations |
|---|---|
| Universal guarantees of $\lfloor n/5\rfloor$ and $\lfloor n/4\rfloor$ | `fifth_lower`, `quarter_lower`, `wt_fifth`, `wt_quarter` |
| At most $4(e+1)$ uncovered positions for $e$ interior extrema | `few_extrema` |
| Staircase bounds at squares and at every length | `wt_square_upper`, `wt_sqrt_upper` |
| Extremal definition, disjointness bound and truncation of witnesses | `wt_spec`, `length_cap`, `twins_prefix` |
| Exact values through length ten: 0, 1, 1, 1, 2, 2, 2, 3, 3, 3 | `wt_1` through `wt_10` |
| One assignment of layer sizes that forces unused positions for every alignment | `exists_simultaneous_failures`, `exists_rank_word`, `ternary_layer_family` |
| Linear defect, strict upper bound and negation of sublinear defect | `linear_defect_all_large`, `wt_linear_upper`, `dgr_conjecture_disproved`, `defect_not_sublinear` |

For exact definitions and theorem statements see [Core](WeakTwins/Core.lean) and [LayeredLinearDefect](WeakTwins/LayeredLinearDefect.lean).

### Computational results

The eight-position transfer certificate has 64 rows and 484 implications. Exhaustive enumeration reaches all 3,628,800 permutations at length ten. A separate integer recurrence verifies the local counting inequalities for an alphabet of 16,384 ranks and base 129, yielding the stronger constant obtained by substituting $A=129^{16383}$. The Lean proof uses the base-three collision and factorial estimates. [Certificate replay](scripts/blocks.py) · [Enumeration](scripts/search.py) · [Integer recurrence and padding tests](scripts/explore_p08.py)

### Reproduction

Run the following commands in PowerShell from the package root. The library uses Lean 4.36.0 and its bundled standard library. For the Python checks install NumPy and Numba in the same Python environment and keep assertions enabled. The verified environment used Python 3.13, NumPy 2.4.3 and Numba 0.68.1.

```powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw 'Build failed' }
foreach ($module in 'WeakTwins.Core','WeakTwins.LayeredLinearDefect','WeakTwins') {
    lake env leanchecker --fresh $module
    if ($LASTEXITCODE) { throw "Kernel check failed for $module" }
}
rg -n '\b(sorry|admit|axiom|unsafe|partial|native_decide|ofReduceBool)\b' WeakTwins WeakTwins.lean
if ($LASTEXITCODE -ne 1) { throw 'Expected zero matches' }
$names = 'fifth_lower quarter_lower wt_fifth wt_quarter few_extrema wt_square_upper wt_sqrt_upper wt_spec length_cap twins_prefix wt_1 wt_2 wt_3 wt_4 wt_5 wt_6 wt_7 wt_8 wt_9 wt_10 exists_simultaneous_failures exists_rank_word ternary_layer_family linear_defect_all_large wt_linear_upper dgr_conjecture_disproved defect_not_sublinear'.Split(' ')
@('import WeakTwins') + @($names | ForEach-Object { "#print axioms WeakTwins.$_" }) | lake env lean --stdin
if ($LASTEXITCODE) { throw 'Dependency audit failed' }
foreach ($script in 'blocks','search','explore_p08') {
    python -B "scripts/$script.py"
    if ($LASTEXITCODE) { throw "Verification failed for $script" }
}
foreach ($pass in 1,2) {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/weak_twins.tex
    if ($LASTEXITCODE) { throw "Paper build failed on pass $pass" }
}
```

With Make installed, `make -C paper -B` builds the paper and `make -C paper clean` removes the auxiliary files.

### Formalization and acknowledgments

Of the 27 declarations audited above, `twins_prefix` reports `[propext]`. Each of the other 26 reports `[propext, Classical.choice, Quot.sound]`. The Lean proof is independent of Python. Manuscript preparation and packaging were AI-assisted. Released under the [MIT License](LICENSE).

## 中文说明

弱孪生是排列中两条等长、下标互斥的子序列。两条子序列在每一步同时上升或同时下降。$wt(n)$ 表示每个 $n$ 元排列都能保证的最大长度，长度按其中一条子序列计算。

**线性缺口。** 令 $A=3^{2^{1024}-1}$。对每个 $n\ge6A$，都存在一个分层排列，使任意一对弱孪生留下超过 $n/(65536A)$ 个位置。于是 $wt(n)/n$ 与 $1/2$ 之间始终有固定的正间隔，否定了 2021 年论文第 4 节提出的渐近猜想。构造的每层内部递增，前一层的值全部大于后一层。层大小由一串整数决定，证明通过有限计数选出一串对所有下标配对方式同时有效的整数。[分层证明](WeakTwins/LayeredLinearDefect.lean)

**一般下界与精确值。** 八位置证书给出 $wt(n)\ge\lfloor n/4\rfloor$。若一个排列有 $e$ 个内部极值，则可找到一对弱孪生，使剩余位置至多为 $4(e+1)$。长度 1 至 10 的精确值依次为 0、1、1、1、2、2、2、3、3、3。[定义与证明](WeakTwins/Core.lean)

**复现。** 在包根目录执行上方 PowerShell 命令。Lean 内核验证三进制版本。Python 另用整数递推验证 129 进制版本所需的常数，并复核局部证书、小规模最优值和补层构造。129 进制版本将公式中的 $A$ 缩小为 $129^{16383}$。三对下标的抽样实验仅报告有限样本结果。[论文](paper/weak_twins.pdf) · [实验脚本](scripts/)
