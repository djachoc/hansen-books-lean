[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.17

**Depends on:** Definition (7.21 leverage), Theorem 6.15

**Regime.** i.i.d. regressors, positive definite second moment matrix and finite rth moment for r at least two.

**Delivers.** Uniform little-o probability rate for maximum leverage.

**Statement.**
**Theorem 7.17** If $X _ {i}$ is i.i.d., $𝑸 _ {X X}\gt0$, and $𝔼\Vert X\Vert^{r}\lt\infty$ for some $r \geq 2$, then $\max _ {1 \leq i \leq n} h _ {i i}=o _ {p}\left(n^{2 / r-1}\right)$.

**Referenced equations:**

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
Let $\lambda _ {\text {min }}(𝑨)$ and $\lambda _ {\text {max }}(𝑨)$ denote the smallest and largest eigenvalues of a symmetric square matrix $𝑨$ and note that $\lambda _ {\text {max }}\left(𝑨^{-1}\right)=\left(\lambda _ {\text {min }}(𝑨)\right)^{-1}$.

Since $\frac{1}{n} 𝑿^{\prime} 𝑿 \underset{p}{\longrightarrow} 𝑸 _ {X X}\gt0$, by the CMT $\lambda _ {\text {min }}\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right) \xrightarrow[p]{ } \lambda _ {\text {min }}\left(𝑸 _ {X X}\right)\gt0$. (The latter is positive since $𝑸 _ {X X}$ is positive definite and thus all its eigenvalues are positive.) Then by the Quadratic Inequality (B.18)

$$
    \begin{aligned}
    h _ {i i} & =X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \cr
    & \leq \lambda _ {\max }\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(X _ {i}^{\prime} X _ {i}\right) \cr
    & =\left(\lambda _ {\min }\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)\right)^{-1} \frac{1}{n}\left\Vert X _ {i}\right\Vert^{2} \cr
    & \leq\left(\lambda _ {\min }\left(𝑸 _ {X X}\right)+o _ {p}(1)\right)^{-1} \frac{1}{n} \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert^{2} . \qquad (7.42)
    \end{aligned}
$$

Theorem 6.15 shows that $𝔼\Vert X\Vert^{r}\lt\infty$ implies $\max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert^{2}=\left(\max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert\right)^{2}=o _ {p}\left(n^{2 / r}\right)$ and thus (7.42) is $o _ {p}\left(n^{2 / r-1}\right)$.

**Note (addendum).** Mathematical completion: Complete self-contained proof without bounded-regressor assumptions: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors with $𝔼\Vert X\Vert^{r} \lt \infty$ for some $r \ge 2$ and $𝑸 _ {XX} = 𝔼[XX'] \gt 0$. (1) *WLLN and Weyl eigenvalue lower bound*: By Lyapunov's inequality, $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{r})^{2/r} \lt \infty$, so `Theorem 6.1` gives $\widehat{𝑸} _ {XX} := n^{-1}𝑿'𝑿 \xrightarrow{p} 𝑸 _ {XX} \gt 0$. By Weyl's perturbation bound $\vert\lambda _ {\min}(\widehat{𝑸} _ {XX}) - \lambda _ {\min}(𝑸 _ {XX})\vert \le \Vert\widehat{𝑸} _ {XX} - 𝑸 _ {XX}\Vert _ {F}$ (Horn and Johnson (2012, Corollary 6.3.8)) and `Theorem 6.6`, $\lambda _ {\min}(\widehat{𝑸} _ {XX}) \xrightarrow{p} \lambda _ {0} := \lambda _ {\min}(𝑸 _ {XX}) \gt 0$, so $E _ {n} := \lbrace\lambda _ {\min}(\widehat{𝑸} _ {XX}) \ge \lambda _ {0}/2\rbrace$ satisfies $ℙ(E _ {n}) \to 1$. (2) *Rayleigh–Ritz bound*: On $E _ {n}$, $𝑿'𝑿 = n\widehat{𝑸} _ {XX} \gt 0$ is invertible, and by the Rayleigh–Ritz theorem (Horn and Johnson (2012, Theorem 4.2.2), corresponding to the spectral norm $\Vert 𝑨\Vert _ {\mathrm{op}} = \lambda _ {\max}(𝑨)$ in (B.18)), $h _ {ii} = n^{-1}X _ {i}'\widehat{𝑸} _ {XX}^{-1}X _ {i} \le n^{-1}\lambda _ {\max}(\widehat{𝑸} _ {XX}^{-1})\Vert X _ {i}\Vert^{2} = (\lambda _ {\min}(\widehat{𝑸} _ {XX}))^{-1}n^{-1}\Vert X _ {i}\Vert^{2} \le 2\lambda _ {0}^{-1}n^{-1}\max _ {1 \le j \le n}\Vert X _ {j}\Vert^{2}$. (3) *Truncated-Markov bound for* $\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2}$ (including $r = 2$, i.e., $W _ {i} = \Vert X _ {i}\Vert^{2} \in L^{1}$): Fix any ${\eta \gt 0}$ and set $W _ {i} := \Vert X _ {i}\Vert^{r} \in L^{1}(ℙ)$. By Boole's union bound, identical distributions, and Markov's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.3`), $ℙ[n^{-2/r}\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2} \gt \eta]$ ${} = ℙ[\bigcup _ {i=1}^{n}\lbrace W _ {i} \gt n\eta^{r/2}\rbrace]$ ${} \le \sum _ {i=1}^{n}ℙ[W _ {i} \gt n\eta^{r/2}]$ ${} \le (n\eta^{r/2})^{-1}\sum _ {i=1}^{n}𝔼[W _ {i}\mathbb{1}\lbrace W _ {i} \gt n\eta^{r/2}\rbrace]$ ${} = \eta^{-r/2}𝔼[\Vert X\Vert^{r}\mathbb{1}\lbrace\Vert X\Vert^{r} \gt n\eta^{r/2}\rbrace]$ ${} \to 0$ as $n \to \infty$ by the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`). Thus $n^{-1}\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2} = o _ {p}(n^{2/r - 1})$, and combining with $ℙ(E _ {n}^{c}) \to 0$ yields $\max _ {1 \le i \le n} h _ {ii} = o _ {p}(n^{2/r - 1})$ (in particular $o _ {p}(1)$ at $r = 2$ under $𝔼\Vert X\Vert^{2} \lt \infty$ alone; note also $\max _ {1 \le i \le n} h _ {ii} \ge n^{-1}\sum _ {i=1}^{n} h _ {ii} = k/n$ on $E _ {n}$). Finite second moments are indispensable: for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$ ($k = 1$), $\max _ {1 \le i \le n} h _ {ii} = \max _ {1 \le i \le n} X _ {i}^{2}/\sum _ {j=1}^{n} X _ {j}^{2}$ converges in distribution to a nondegenerate random variable on $(0, 1)$ rather than ${0}$.

**Note.** Section 7.21 uses eigenvalue convergence to bound each leverage and applies the moment bound for the maximum regressor norm. Section 7.21 Asymptotic Leverage. Source passage: Ch_07/Ch_07.md, lines 1325-1325; proof lines 1310-1323; manuscript p. 189.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L2091-L2227)
