[Econometrics: records](../README.md) / [`ch29`](README.md)

### Assumption 29.2

**Depends on:** Definition (29.12 best sparse approximation and error)

**Regime.** High-dimensional projection model; sparse approximation error sequence r_K decaying at polynomial rate O(K^{-s}) with s > 1.

**Statement.**
**Assumption 29.2 Approximate Sparsity**. For some $s\gt1, r _ {K}=O\left(K^{-s}\right)$.

**Note (addendum).** Mathematical completion: Because $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿$ is random in random-design regression, interpret $r _ {K} = O(K^{-s})$ ($s \gt 1$) as a uniform stochastic bound $r _ {K} \le C K^{-s}$ for all $1 \le K \le p$ on an event of probability approaching ${1}$ as $n \to \infty$ (with $\overline{B} _ {K} = \lbrace\Vert b\Vert _ {0} \le K\rbrace$). Under the additional prediction-norm bias bound $(\beta - \beta _ {K})^{\prime}𝑸 _ {n}(\beta - \beta _ {K}) \le CK^{-2s}$ (needed because $r _ {K} = O(K^{-s})$ bounds only the sup-norm $r _ {K} = \Vert 𝑸 _ {n}(\beta - \beta _ {K})\Vert _ {\infty}$, and the book states no rate), balancing the $K$-sparse estimation variance $K(\log p)/n$ against this squared approximation bias $K^{-2s}$ at the oracle truncation $K^{\ast} \asymp (n/\log p)^{1/(2s+1)}$ yields the approximate-sparsity regression-fit rate $((\log p)/n)^{2s/(2s+1)}$ (Belloni, Chen, Chernozhukov, and Hansen (2012, Theorem 1); cf. Wainwright (2019, Theorem 7.19) for $\ell _ {q}$-ball oracle inequalities), which converges to the exact-sparsity rate $(\log p)/n$ as $s \to \infty$.

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 517-517; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626) (2) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/SparseAssumptions.lean#L56-L65)
