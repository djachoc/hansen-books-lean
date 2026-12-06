[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.5

**Depends on:** Definition 10.2

**Regime.** Bootstrap weak convergence and a discontinuity set with zero probability under the stated condition.

**Delivers.** Bootstrap weak convergence of the transformed sequence.

**Statement.**
**Theorem 10.5 Bootstrap Continuous Mapping Theorem**
If $Z _ {n}^{\ast} \xrightarrow[d^{\ast}]{ } Z$ as $n \rightarrow \infty$ and $g: ℝ^{m} \rightarrow ℝ^{k}$ has the set of discontinuity points $D _ {g}$ such that $ℙ^{\ast}\left[Z^{\ast} \in D _ {g}\right]=0$, then $g\left(Z _ {n}^{\ast}\right) \xrightarrow[d^{\ast}]{ } g(Z)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (printed slip).** The condition on the set of discontinuity points is printed as $ℙ^{\ast}\left[Z^{\ast} \in D _ {g}\right]=0$, with the bootstrap probability and a $Z^{\ast}$ that is not defined. As in the ordinary continuous mapping theorem, the condition concerns the limit $Z$: read $ℙ\left[Z \in D _ {g}\right]=0$.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.5`): Read the continuity condition with the true limit $Z \in ℝ^m$, namely $ℙ(Z \in D _ g) = 0$ for the Borel set $D _ g \subset ℝ^m$ of discontinuity points of $g : ℝ^m \to ℝ^k$ (noting the printed slip $ℙ^\ast[Z^\ast \in D _ g] = 0$). Fix any continuity point $y \in C(G _ g)$ of the CDF $G _ g$ of $g(Z)$, and let $\lbrace n'\rbrace$ be an arbitrary subsequence of $ℕ$. By the subsequence characterization of `Definition 10.2`, there exists a further subsequence $\lbrace n''\rbrace$ and an event $\Omega _ 0 \in ℱ$ with $ℙ(\Omega _ 0) = 1$ such that for every $\omega \in \Omega _ 0$, the regular conditional law $\mu _ {n''}^\ast(\omega) = ℒ^\ast(Z _ {n''}^\ast)(\omega)$ converges weakly to $\mu = ℒ(Z)$ on $(ℝ^m, ℬ(ℝ^m))$. For each fixed $\omega \in \Omega _ 0$, since $\mu(D _ g) = ℙ(Z \in D _ g) = 0$, the ordinary Continuous Mapping Theorem (`Theorem 6.7`) applied to the deterministic sequence of probability measures $\lbrace\mu _ {n''}^\ast(\omega)\rbrace$ gives $\mu _ {n''}^\ast(\omega) \circ g^{-1} \Rightarrow \mu \circ g^{-1}$, and since $y \in C(G _ g)$, $ℙ^\ast(g(Z _ {n''}^\ast) \le y)(\omega) \to ℙ(g(Z) \le y)$. Because every subsequence $\lbrace n'\rbrace$ has a further subsequence $\lbrace n''\rbrace$ along which $ℙ^\ast(g(Z _ {n''}^\ast) \le y) \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} ℙ(g(Z) \le y)$, Riesz's subsequence criterion implies $ℙ^\ast(g(Z _ n^\ast) \le y) \xrightarrow{p} ℙ(g(Z) \le y)$ along the full sequence, i.e. $g(Z _ n^\ast) \xrightarrow{d^\ast} g(Z)$. Dropping $ℙ(Z \in D _ g) = 0$ falsifies the claim: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n^\ast = \bar{Y}^\ast - \mu \xrightarrow{d^\ast} 0 = Z$, and $g(z) = \mathbb{1}\lbrace z \gt 0\rbrace$ ($D _ g = \lbrace0\rbrace$), then $ℙ^\ast(g(Z _ n^\ast) \le 1/2) = ℙ^\ast(\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \le -\sqrt{n}\bar{Y}) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 1 = ℙ(g(0) \le 1/2)$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 580-581; manuscript p. 273.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L1157-L1212)
