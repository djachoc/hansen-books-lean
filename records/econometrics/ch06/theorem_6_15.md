[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.15

**Depends on:** Definition 6.4, Definition 6.1

**Regime.** Uniform integrability of the rth powers of the absolute observations. No independence hypothesis is stated.

**Delivers.** Convergence in probability of the sample maximum of the absolute observations scaled by n to the power −1/r to zero.

**Statement.**
**Theorem 6.15** If $\left\vert Y _ {i}\right\vert^{r}$ is uniformly integrable, then as $n \rightarrow \infty$

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert Y _ {i}\right\vert \xrightarrow[p]{ } 0 . \qquad (6.6)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (hypotheses, zero-dependence generality, and omitted proof): Assume $r \gt 0$ and $(Y _ {i}) _ {i \ge 1}$ are real random variables (or $ℝ^{k}$-valued random vectors on replacing $\vert Y _ {i}\vert$ with $\Vert Y _ {i}\Vert$) satisfying $𝔼\vert Y _ {i}\vert^{r} \lt \infty$ for all $i \ge 1$ and `Definition 6.4` for $Z _ {i} = \vert Y _ {i}\vert^{r}$, so $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt M\rbrace] = 0$; crucially, *no* independence, stationarity, or identical-distribution condition on $(Y _ {i}) _ {i \ge 1}$ is required! Both $r \gt 0$ and uniform integrability of $\vert Y _ {i}\vert^{r}$ are indispensable: for $r \lt 0$, $Y _ {i} \equiv 1$ gives $n^{-1/r}\max _ {1 \le i \le n}\vert Y _ {i}\vert = n^{1/\vert r\vert} \to \infty$; and under uniform $L^{r}$-boundedness $\sup _ {i \ge 1}𝔼\vert Y _ {i}\vert^{r} = 1$ without uniform integrability—for example, independent $Y _ {i} \ge 0$ with $ℙ[Y _ {i} = 2^{m/r}] = 2^{-m}$ and $ℙ[Y _ {i} = 0] = 1 - 2^{-m}$ on $2^{m-1} \lt i \le 2^{m}$—along $n = 2^{m}$ we have $ℙ[n^{-1/r}\max _ {1 \le i \le n} Y _ {i} \ge 1] \ge 1 - (1 - 2^{-m})^{2^{m-1}} \to 1 - e^{-1/2} \gt 0$. *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 9.7`): Fix any ${\delta \gt 0}$. Because $u \mapsto u^{r}$ is strictly increasing on $[0, \infty)$ for $r \gt 0$, $\lbrace\max _ {1 \le i \le n}\vert Y _ {i}\vert \gt \delta n^{1/r}\rbrace = \bigcup _ {i=1}^{n}\lbrace\vert Y _ {i}\vert \gt \delta n^{1/r}\rbrace = \bigcup _ {i=1}^{n}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace$. By Boole's union bound (finite subadditivity, requiring no independence) and truncated Markov's inequality $ℙ[\vert Y _ {i}\vert^{r} \gt n\delta^{r}] \le (n\delta^{r})^{-1}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ (`hansen_2022_probabilitystatistics :: Theorem 7.3`), $ℙ[n^{-1/r}\max _ {1 \le i \le n}\vert Y _ {i}\vert \gt \delta]$ ${} \le \sum _ {i=1}^{n}ℙ[\vert Y _ {i}\vert^{r} \gt n\delta^{r}]$ ${} \le \frac{1}{n\delta^{r}}\sum _ {i=1}^{n}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \le \frac{1}{\delta^{r}}\max _ {1 \le i \le n}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \le \frac{1}{\delta^{r}}\sup _ {i \ge 1}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \to 0$ as $n \to \infty$ since $n\delta^{r} \to \infty$, establishing (6.6) (for identically distributed $Y _ {i}$ with $𝔼\vert Y _ {1}\vert^{r} \lt \infty$, `hansen_2022_probabilitystatistics :: Theorem A.26` implies $\lbrace\vert Y _ {i}\vert^{r}\rbrace$ is uniformly integrable, yielding $\max _ {1 \le i \le n}\vert Y _ {i}\vert = o _ {p}(n^{1/r})$, and the same proof holds for triangular arrays $\lbrace Y _ {ni} : 1 \le i \le n\rbrace$ with $\lim _ {M \to \infty}\sup _ {n \ge 1}\max _ {1 \le i \le n}𝔼[\vert Y _ {ni}\vert^{r}\mathbb{1}\lbrace\vert Y _ {ni}\vert^{r} \gt M\rbrace] = 0$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 195-199; manuscript p. 161.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1158-L1330). Also: [`theorem_6_15_array`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1345-L1358)
