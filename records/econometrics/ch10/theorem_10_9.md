[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.9

**Depends on:** Definition (10.13 normalized bootstrap variance estimator), Definition 10.2, Definition 10.1

**Regime.** Normalized sample and bootstrap roots have the same weak limit, squared bootstrap roots uniformly integrable.

**Delivers.** Replication variance converges to the conditional variance, which converges to the limiting variance.

**Statement.**
**Theorem 10.9** If (10.15) and (10.16) hold for some sequence $a _ {n}$ and $\left\Vert Z _ {n}^{\ast}\right\Vert^{2}$ is uniformly integrable, then as $B \rightarrow \infty$

$$
    \widehat{𝑽} _ {\theta}^{\text {boot,B }} \underset{p^{\ast}}{\longrightarrow} \widehat{𝑽} _ {\theta}^{\text {boot }}=\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast}\right],
$$

and as $n \rightarrow \infty$

$$
    \widehat{𝑽} _ {\theta}^{\text {boot }} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[\xi] .
$$

**Referenced equations:**

$$
    Z _ {n}=a _ {n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \xi \qquad (10.15)
$$

$$
    Z _ {n}^{\ast}=a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.16)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.9`): Read $\mathop{\mathrm{var}}\nolimits[Z _ n^\ast]$ in the first display as the conditional bootstrap variance $\widehat{𝑽} _ \theta^{\mathrm{boot}} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast]$. Importantly, in downstream applications (`Result (10.13 variance consistency for the mean)`, `Theorem 10.10`, `Theorem 10.12`), one proves $𝔼^\ast[\Vert Z _ n^\ast\Vert^4] = O _ p(1)$ rather than $\sup _ n 𝔼[\Vert Z _ n^\ast\Vert^4] \lt \infty$ (indeed in `Theorem 10.10` with $g(x) = x^2$, $𝔼[\Vert Z _ n^\ast\Vert^2] = \infty$ whenever $𝔼[\vert h(Y)\vert^4] = \infty$); thus the sharp Lean-4 hypothesis for `Theorem 10.9` is **conditional uniform integrability in probability** of $\Vert Z _ n^\ast\Vert^2$, namely $\lim _ {M \to \infty} \limsup _ {n \to \infty} ℙ(𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \gt \epsilon) = 0$ for all ${\epsilon \gt 0}$ (together with $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ $ℙ$-a.s. for each $n$), which is strictly implied *both* by unconditional uniform integrability of $\Vert Z _ n^\ast\Vert^2$ (via Markov's inequality $ℙ(𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \gt \epsilon) \le \epsilon^{-1}𝔼[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$) *and* by $𝔼^\ast[\Vert Z _ n^\ast\Vert^{2+\delta}] = O _ p(1)$ for any ${\delta \gt 0}$ (via conditional Markov $𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \le M^{-\delta/2}𝔼^\ast[\Vert Z _ n^\ast\Vert^{2+\delta}]$). *(1) Limit as* $B \to \infty$ *at fixed* $n$: For every $\omega$ in the $\text{probability-}{1}$ event $\lbrace 𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty\rbrace$, $\lbrace Z _ n^\ast(b)\rbrace _ {b=1}^B$ are i.i.d. under $ℙ^\ast(\cdot \mid \omega)$ in $L^2(ℙ^\ast(\cdot \mid \omega))$, so Kolmogorov's WLLN (`Theorem 6.1`) and CMT (`Theorem 6.6`) on $(\Omega^\ast, ℙ^\ast(\cdot \mid \omega))$ give $\bar{Z} _ n^\ast = \frac{1}{B}\sum _ {b=1}^B Z _ n^\ast(b) \overset{ℙ^\ast(\cdot \mid \omega)\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 𝔼^\ast[Z _ n^\ast]$ and $\frac{1}{B}\sum _ {b=1}^B Z _ n^\ast(b)Z _ n^\ast(b)' \overset{ℙ^\ast(\cdot \mid \omega)\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}]$, whence $ℙ^\ast(\Vert\widehat{𝑽} _ \theta^{\mathrm{boot},B} - \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast]\Vert \gt \epsilon)(\omega) \to 0$ $\text{a.s.-}ℙ$ and hence in probability as $B \to \infty$. *(2) Limit as* $n \to \infty$: Define the bounded continuous maps $\psi _ M(z) = (z z') \min(1, M / \Vert z\Vert^2)$ (with $\psi _ M(0) = 0$) and $\phi _ M(z) = z \min(1, M^{1/2}/\Vert z\Vert)$ for $M \gt 0$. By (10.16) and the subsequence characterization (`Definition 10.2`), along every subsequence $\lbrace n'\rbrace$ there is $\lbrace n''\rbrace$ along which $ℒ^\ast(Z _ {n''}^\ast)(\omega) \Rightarrow ℒ(\xi)$ $\text{a.s.-}ℙ$, so bounded continuous convergence gives $𝔼^\ast[\psi _ M(Z _ n^\ast)] \xrightarrow{p} 𝔼[\psi _ M(\xi)]$ and $𝔼^\ast[\phi _ M(Z _ n^\ast)] \xrightarrow{p} 𝔼[\phi _ M(\xi)]$ as $n \to \infty$ for each $M \gt 0$. Conditional UI in probability implies $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] = O _ p(1)$, so monotone convergence on $\mathop{\mathrm{tr}}\nolimits 𝔼[\psi _ M(\xi)] \le \mathop{\mathrm{plim}}\nolimits\inf 𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ ensures $𝔼[\Vert\xi\Vert^2] \lt \infty$, hence $𝔼[\psi _ M(\xi)] \to 𝔼[\xi\xi']$ and $𝔼[\phi _ M(\xi)] \to 𝔼[\xi]$ as $M \to \infty$ by dominated convergence; meanwhile $\Vert 𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}] - 𝔼^\ast[\psi _ M(Z _ n^\ast)]\Vert _ F \le 𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$ and $\Vert 𝔼^\ast[Z _ n^\ast] - 𝔼^\ast[\phi _ M(Z _ n^\ast)]\Vert \le M^{-1/2}𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$ both vanish in probability as $M \to \infty$ uniformly in large $n$. Thus a ${3\epsilon}$ argument gives $𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}] \xrightarrow{p} 𝔼[\xi\xi']$ and $𝔼^\ast[Z _ n^\ast] \xrightarrow{p} 𝔼[\xi]$, so $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[\xi]$ and hence $\xrightarrow{p^\ast}$ by `Theorem 10.1` (note (10.15) is only used to identify $\mathop{\mathrm{var}}\nolimits[\xi]$ as the asymptotic variance $𝑽 _ \theta$ of $Z _ n$). **Counterexample without UI (Ghosh, Parr, Singh, and Babu (1984, Theorem 1)):** Take $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and $g(x) = x + \exp(e^{x^2}) - e \in C^\infty(ℝ)$; then $g(0) = 0$ and $g'(0) = 1$ so $Z _ n^\ast = \sqrt{n}(g(\bar{Y}^\ast) - g(\bar{Y})) \xrightarrow{d^\ast} \mathrm{N}(0, 1)$ by `Theorem 10.7`, yet $ℙ(\max _ {1 \le i \le n} Y _ i \ge \sqrt{1.5\log n}) \to 1$ and the single atom $\bar{Y}^\ast = \max _ i Y _ i$ has conditional mass $\ge n^{-n} = e^{-n\log n}$ with $g(\max _ i Y _ i)^2 \ge \exp(2 n^{3/2})$, driving $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] \ge \frac{1}{8} n \exp(2 n^{3/2} - n\log n) \xrightarrow{p} +\infty$.

**Note.** Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 665-675; manuscript p. 275.

**Note (references).** (1) Ghosh, Malay, William C. Parr, Kesar Singh, and G. Jogesh Babu (1984): “A note on bootstrapping the sample median,” *The Annals of Statistics*, 12, 1130-1135. · [DOI 10.1214/aos/1176346731](https://doi.org/10.1214/aos/1176346731)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1527-L1547). Also: [`theorem_10_9`](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1385-L1417)
