[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.3

**Depends on:** Definition 10.1, Theorem 6.6

**Regime.** Bootstrap convergence in probability to a constant and continuity of the map at that constant.

**Delivers.** Convergence in bootstrap probability after continuous mapping.

**Statement.**
**Theorem 10.3 Bootstrap Continuous Mapping Theorem.** If $Z _ {n}^{\ast} \xrightarrow[p^{\ast}]{ } c$ as $n \rightarrow \infty$ and $g(\cdot)$ is continuous at $c$, then $g\left(Z _ {n}^{\ast}\right) \xrightarrow[p^{\ast}]{ } g(c)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "The proof is essentially identical to that of Theorem 6.6 so is omitted."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.3`): Let $g : ℝ^m \to ℝ^k$ be continuous at a deterministic vector $c \in ℝ^m$ (or defined on an open neighborhood $U \ni c$ with measurable extension outside $U$). Fix any ${\epsilon \gt 0}$; by continuity of $g$ at $c$, there exists ${\delta \gt 0}$ (with $B(c, \delta) \subset U$) such that $\Vert z - c\Vert \le \delta \implies \Vert g(z) - g(c)\Vert \le \epsilon$. Taking contrapositives gives the pointwise event inclusion $\lbrace\Vert g(Z _ n^\ast) - g(c)\Vert \gt \epsilon\rbrace \subset \lbrace\Vert Z _ n^\ast - c\Vert \gt \delta\rbrace$ on $\Omega \times \Omega^\ast$, whence monotonicity of regular conditional probability $ℙ^\ast$ yields $0 \le ℙ^\ast(\Vert g(Z _ n^\ast) - g(c)\Vert \gt \epsilon) \le ℙ^\ast(\Vert Z _ n^\ast - c\Vert \gt \delta) \xrightarrow{p} 0$ by `Definition 10.1`, proving $g(Z _ n^\ast) \xrightarrow{p^\ast} g(c)$ (more generally, if $Z _ n^\ast \xrightarrow{p^\ast} Z$ for a random vector $Z$ with $ℙ(Z \in C(g)) = 1$, equivalence of $p^\ast$-convergence with unconditional convergence in probability on $(\Omega \times \Omega^\ast, ℙ \otimes ℙ^\ast)$ from `Definition 10.1` plus the continuous mapping theorem for convergence in probability to a random limit (van der Vaart (1998, Theorem 2.3)) immediately yields $g(Z _ n^\ast) \xrightarrow{p^\ast} g(Z){}$). Continuity at $c$ cannot be dropped: for $g(z) = \mathbb{1}\lbrace z \gt 0\rbrace$ at $c = 0$ and $Z _ n^\ast = \bar{Y}^\ast - \mu$ with $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n^\ast \xrightarrow{p^\ast} 0$ while $ℙ^\ast(g(Z _ n^\ast) = 1) = ℙ^\ast(\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \gt -\sqrt{n}\bar{Y}) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} g(0) = 0$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 562-562; manuscript p. 272.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L727-L744)
