[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.7

**Depends on:** Definition 9.1, Theorem 1.2, Theorem 7.3

**Regime.** Uniform integrability of the rth absolute powers of the observations.

**Delivers.** The sample maximum divided by n to the power 1/r converges to zero in probability.

**Statement.**
**Theorem 9.7** If $\left\vert X _ {i}\right\vert^{r}$ is uniformly integrable then as $n \rightarrow \infty$

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert \xrightarrow[p]{ } 0 . \qquad (9.10)
$$

**Proof.**
Take any ${\delta\gt0}$. The event $\left\lbrace\max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert\gt\delta n^{1 / r}\right\rbrace$ means that at least one of the $\left\vert X _ {i}\right\vert$ exceeds $\delta n^{1 / r}$, which is the same as the event $\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert\gt\delta n^{1 / r}\right\rbrace$ or equivalently $\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt\delta^{r} n\right\rbrace$. By Booles' Inequality (Theorem 1.2.6) and Markov's inequality (Theorem 7.3)

$$
    \begin{aligned}
    ℙ\left[n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert\gt\delta\right] & =ℙ\left[\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt\delta^{r} n\right\rbrace\right] \cr
    & \leq \sum _ {i=1}^{n} ℙ\left[\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right] \cr
    & \leq \frac{1}{n \delta^{r}} \sum _ {i=1}^{n} 𝔼\left[\left\vert X _ {i}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right\rbrace\right] \cr
    & =\frac{1}{\delta^{r}} \max _ {i \leq n} 𝔼\left[\left\vert X _ {i}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right\rbrace\right] .
    \end{aligned}
$$

Since $\left\vert X _ {i}\right\vert^{r}$ is uniformly integrable, the final expression converges to zero as $n \delta^{r} \rightarrow \infty$. This establishes (9.10).

**Note (printed slip).** The last step replaces an average by its maximum with an equals sign. The argument uses an upper bound and requires $\leq$.

**Note (addendum).** Mathematical completion (hypotheses, inequality fix, zero-dependence generality, and Pareto sharpness): Requires $r \gt 0$ and $𝔼\vert X _ {i}\vert^{r} \lt \infty$ for every $i \ge 1$ so $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt M\rbrace] = 0$ (cf. `hansen_2022_econometrics :: Theorem 6.15`, `hansen_2022_econometrics :: Theorem 7.16`, and `hansen_2022_econometrics :: Theorem 7.17`): for $r = 0$, $n^{-1/r}$ is undefined; for $r \lt 0$, $X _ {i} \equiv 1$ has uniformly integrable $\vert X _ {i}\vert^{r} \equiv 1$ yet $n^{-1/r}\max _ {1 \le i \le n} \vert X _ {i}\vert = n^{1/\vert r\vert} \to \infty$; and under Definition 9.1's $\limsup$ alone without $𝔼\vert X _ {1}\vert^{r} \lt \infty$, line 560's bound $\delta^{-r}\max _ {1 \le i \le n} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ equals $+\infty$ for every $n \ge 1$. In the printed proof, note also that line 560 writes $=$ where $\le$ holds ($\frac{1}{n}\sum _ {i=1}^{n} a _ {i} \le \max _ {1 \le i \le n} a _ {i}$): strict monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ for $r \gt 0$ gives $\lbrace\vert X _ {i}\vert \gt \delta n^{1/r}\rbrace = \lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace$, part 6 of Theorem 1.2 iterated gives Boole's union bound, and $\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace \le (n\delta^{r})^{-1}\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace$ (refining Theorem 7.3) yields $ℙ[n^{-1/r}\max _ {1 \le i \le n} \vert X _ {i}\vert \gt \delta] \le \delta^{-r}\max _ {1 \le i \le n} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace] \le \delta^{-r}\sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace] \to 0$ as $n\delta^{r} \to \infty$. Crucially, *no* independence or stationarity assumption on $\lbrace X _ {i}\rbrace$ is needed (extending verbatim to arrays $\lbrace X _ {ni} : 1 \le i \le n\rbrace$ with $\lim _ {M \to \infty} \sup _ {n \ge 1} \max _ {1 \le i \le n} 𝔼[\vert X _ {ni}\vert^{r}\mathbb{1}\lbrace\vert X _ {ni}\vert^{r} \gt M\rbrace] = 0$ and vector norms $\Vert X _ {i}\Vert$), and the $o _ {p}(n^{1/r})$ rate is sharp: for i.i.d. Pareto $X _ {i} \ge 1$ with $ℙ[X _ {i} \gt x] = x^{-\alpha}$ (${\alpha \gt 0}$), $\max _ {1 \le i \le n} X _ {i} = o _ {p}(n^{1/r})$ for all $0 \lt r \lt \alpha$, whereas at $r = \alpha$, $𝔼[X _ {i}^{\alpha}] = \infty$ and $ℙ[n^{-1/\alpha}\max _ {1 \le i \le n} X _ {i} \le x] = (1 - x^{-\alpha}/n)^{n} \to e^{-x^{-\alpha}}$ ($x \gt 0$).

**Note.** Section 9.6 Uniform Stochastic Bounds. Source passage: Ch_09/Ch_09.md, lines 213-217; proof lines 553-564; manuscript p. 183.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L879-L982). Also: [`theorem_9_7_array`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2277-L2379), [`theorem_9_7_normed`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2381-L2415)
