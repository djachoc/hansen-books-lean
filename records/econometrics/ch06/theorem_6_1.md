[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.1

**Depends on:** Definition 6.1

**Regime.** i.i.d. random vectors with finite expected norm.

**Delivers.** Convergence in probability of the sample mean to the population expectation.

**Statement.**
**Theorem 6.1 Weak Law of Large Numbers (WLLN)**  
If $Y _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert Y\Vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i} \underset{p}{\longrightarrow} 𝔼[Y] .
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of vector WLLN): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. (pairwise independence with identical distribution $Y _ {i} \stackrel{d}{=} Y$ suffices) Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) with $𝔼\Vert Y\Vert \lt \infty$; since $\vert y _ {j}\vert \le \Vert y\Vert \le \sum _ {\ell=1}^{k} \vert y _ {\ell}\vert$, $𝔼\Vert Y\Vert \lt \infty$ holds iff $𝔼\vert Y _ {j}\vert \lt \infty$ for every $j = 1, \dots, k$, so $\mu := 𝔼[Y] \in ℝ^{k}$ is finite (the first-moment condition cannot be dropped: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, $\bar{Y} \stackrel{d}{=} Y _ {1}$ for all $n$ and fails to converge in probability). To prove $\bar{Y} \xrightarrow{p} \mu$ directly in $ℝ^{k}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 7.4` and `hansen_2022_probabilitystatistics :: Theorem 7.6`), set $\widetilde{Y} _ {i} := Y _ {i} - \mu$, so $(\widetilde{Y} _ {i}) _ {i \ge 1}$ are i.i.d. with $𝔼[\widetilde{Y} _ {1}] = 0$, $𝔼\Vert\widetilde{Y} _ {1}\Vert \le 2𝔼\Vert Y\Vert \lt \infty$, and $n^{-1}\sum _ {i=1}^{n} \widetilde{Y} _ {i} = \bar{Y} - \mu$. Fix ${\delta \gt 0}$ and ${\eta \gt 0}$, and put $\epsilon := \delta\eta/3 \gt 0$. Because $\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace \to 0$ pointwise as $C \to \infty$ and is dominated by $\Vert\widetilde{Y} _ {1}\Vert \in L^{1}$, the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`) provides $C \in (0, \infty)$ such that $𝔼[\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace] \le \epsilon$. Decompose $\widetilde{Y} _ {i} = W _ {i} + R _ {i}$ with $W _ {i} := \widetilde{Y} _ {i}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {i}\Vert \le C\rbrace - 𝔼[\widetilde{Y} _ {1}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \le C\rbrace]$ and $R _ {i} := \widetilde{Y} _ {i}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {i}\Vert \gt C\rbrace - 𝔼[\widetilde{Y} _ {1}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace]$ (using $𝔼[\widetilde{Y} _ {1}] = 0$). By the triangle inequality, $𝔼\Vert R _ {i}\Vert \le 2𝔼[\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace] \le 2\epsilon$, whence $𝔼\Vert\bar{R} _ {n}\Vert \le n^{-1}\sum _ {i=1}^{n} 𝔼\Vert R _ {i}\Vert \le 2\epsilon$. Meanwhile, $(W _ {i}) _ {i=1}^{n}$ are pairwise independent with $𝔼[W _ {i}] = 0$ and $\Vert W _ {i}\Vert \le 2C$, so $𝔼[W _ {i}^{\prime}W _ {j}] = 0$ for $i \ne j$ and $(𝔼\Vert\bar{W} _ {n}\Vert)^{2} \le 𝔼\Vert\bar{W} _ {n}\Vert^{2} = n^{-2}\sum _ {i=1}^{n} 𝔼\Vert W _ {i}\Vert^{2} \le 4C^{2}/n \le \epsilon^{2}$ for all $n \ge 4C^{2}/\epsilon^{2}$. For all $n \ge 36C^{2}/(\delta^{2}\eta^{2})$, Markov's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.3`) gives $ℙ[\Vert\bar{Y} - \mu\Vert \gt \delta] \le \delta^{-1}(𝔼\Vert\bar{W} _ {n}\Vert + 𝔼\Vert\bar{R} _ {n}\Vert) \le 3\epsilon/\delta = \eta$, establishing $\bar{Y} \xrightarrow{p} 𝔼[Y]$.

**Note.** Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 26-31; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L64-L75). Also: [`theorem_6_1_pairwise`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L77-L96)
