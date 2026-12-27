# 实正交矩阵最大元素绝对值的锐下界与 conference 矩阵刚性

设 $u(n)=\min_{O\in O(n)}\max_{i,j}|O_{ij}|$。本文证明：若 $n\equiv2\pmod4$ 且 $n\ge6$，则 $u(n)\ge1/\sqrt{n-1}$。等号成立当且仅当存在相应阶数的对称 conference 矩阵；全部极值矩阵都可通过独立的行列符号变换与置换归一化至此类矩阵。由经典 Paley 构造，若 $q\equiv1\pmod4$ 为奇素数幂，则 $u(q+1)=1/\sqrt q$。

证明的核心是符号舍入不等式：把正交矩阵缩放至最大元素绝对值为 1，设各行平方模之和为 R，亏损为 $d=n-R$，则任意两行的符号向量内积绝对值不超过 $2d$。当 $n\equiv2\pmod4$ 时，不存在三条两两正交的符号行，必有一对符号内积绝对值至少2，因此 $d\ge1$。再分析等号即可得到 conference 刚性。

- [英文论文](paper/main.pdf)；[LaTeX 源码](paper/main.tex)
- [核心 Lean 证明](Lean/Coherence.lean)、[刚性与奇数阶下界](Lean/Rigidity.lean)、[conference 等价刻画](Lean/Conference.lean)
- [验证方法与日志](verification/local-audit.txt)、[整数算术复核](reproduction/orthogonal-coherence-replay.mjs)

这是对 conference 阶数的条件等号存在性刻画，不是证明所有 $n\equiv2\pmod4$ 都存在 conference 矩阵，也不宣称解决 Hadamard 猜想。本文由 AI 实质性辅助研究与撰写，尚未获得独立人类同行评审。研究来源与文献见英文论文和 [PROVENANCE](PROVENANCE.md)。
