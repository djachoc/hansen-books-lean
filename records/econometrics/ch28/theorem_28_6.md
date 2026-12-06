[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.6

**Depends on:** Definition (28.12 true models and model selection rule), Definition 28.1, Definition (28.12 information criterion class)

**Regime.** Finite candidate set $\overline{ℳ}$ containing at least one true model ($\overline{ℳ}^\ast\neq\varnothing$), standard MLE regularity conditions under which $\mathrm{LR}$ between a false model and a true model diverges at rate $n$, and penalty $c(n,K)=o(n)$ as $n\to\infty$.

**Delivers.** Model selection consistency $ℙ[\widehat{ℳ}\in\overline{ℳ}^\ast]\to 1$.

**Statement.**
**Theorem 28.6** Under standard regularity conditions for maximum likelihood estimation, selection based on IC is model selection consistent if $c(n, K)=o(n)$ as $n \rightarrow \infty$.

**Proof.**
Take any two models $ℳ _ {1}$ and $ℳ _ {2}$ where $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ and $ℳ _ {2} \in \overline{ℳ}^{\ast}$. Let their information criteria be written as

$$
    \begin{aligned}
    & \mathrm{IC} _ {1}=-2 \ell _ {1}\left(\widehat{\theta} _ {1}\right)+c\left(n, K _ {1}\right) \cr
    & \mathrm{IC} _ {2}=-2 \ell _ {2}\left(\widehat{\theta} _ {2}\right)+c\left(n, K _ {2}\right) .
    \end{aligned}
$$

Model $ℳ _ {1}$ is selected over $ℳ _ {2}$ if

$$
    \mathrm{LR}\lt c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)
$$

where $\mathrm{LR}=2\left(\ell _ {2}\left(\widehat{\theta} _ {2}\right)-\ell\left(\widehat{\theta} _ {1}\right)\right)$ is the likelihood ratio statistic for testing $ℳ _ {1}$ against $ℳ _ {2}$. Since we have assumed that $ℳ _ {1}$ is not a true model while $ℳ _ {2}$ is true, then LR diverges to $+\infty$ at rate $n$. This means that
for any $\alpha\gt0, n^{-1+\alpha} \mathop{\mathrm{LR}}\nolimits \xrightarrow[p]{ }+\infty$. Furthermore, the assumptions imply $n^{-1+\alpha}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right) \longrightarrow 0$. Fix ${\epsilon\gt0}$. There is an $n$ sufficiently large such that $n^{-1+\alpha}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right)\lt\epsilon$. Thus

$$
    \begin{aligned}
    ℙ\left[\widehat{ℳ}=ℳ _ {1}\right] & \leq ℙ\left[n^{-1+\alpha} \mathop{\mathrm{LR}}\nolimits\lt n^{-1+\alpha}\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \cr
    & \leq ℙ[\mathrm{LR}\lt\epsilon] \rightarrow 0 .
    \end{aligned}
$$

Since this holds for any $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ we deduce that the selected model is in $\overline{ℳ}^{\ast}$ with probability approaching one. This means that the selection criterion is model selection consistent as claimed.

**Note (printed slip).** In the proof, $\mathrm{LR}=2(\ell _ 2(\widehat{\theta} _ 2)-\ell(\widehat{\theta} _ 1))$ omits the subscript ${1}$ on $\ell _ 1(\widehat{\theta} _ 1)$; the penalty step writes $n^{-1+\alpha}(c(n,K _ 1)-c(n,K _ 2))\to 0$ with $K _ 1,K _ 2$ reversed relative to $c(n,K _ 2)-c(n,K _ 1)$ (and for a general $c(n,K)=o(n)$ one must take $\alpha=0$, i.e. $n^{-1}(c(n,K _ 2)-c(n,K _ 1))\to 0$, since $n^{-1+\alpha}c(n,K)$ need not vanish for ${\alpha\gt0}$); and the second line of the probability bound prints $\leq ℙ[\mathrm{LR}\lt\epsilon]$ instead of $\leq ℙ[n^{-1}\mathrm{LR}\lt\epsilon]$ (or $\leq ℙ[n^{-1+\alpha}\mathrm{LR}\lt\epsilon]$, since $\lbrace n^{-1+\alpha}\mathrm{LR}\lt\epsilon\rbrace$ is not contained in $\lbrace\mathrm{LR}\lt\epsilon\rbrace$ for $\alpha\in[0,1)$ and $n\gt1$).

**Note (addendum).** Mathematical completion (exact hypotheses, counterexample on open $\Theta$, and repaired proof): Assume i.i.d. observations from true law $P _ {0}$ with density $g _ {0}$ ($𝔼 _ {0}\vert\log g _ {0}(Y _ {1})\vert \lt \infty$), a *fixed finite* candidate set $\overline{ℳ} = \lbrace ℳ _ {1}, \dots, ℳ _ {M}\rbrace$ with $\overline{ℳ}^{\ast} \ne \varnothing$, uniform LLNs $\sup _ {\theta _ {m} \in \Theta _ {m}}\vert n^{-1}\ell _ {m,n}(\theta _ {m}) - 𝔼 _ {0}[\log f _ {m}(Y _ {1}, \theta _ {m})]\vert \xrightarrow{p} 0$ (`Theorem 22.2`), and a *strict KLIC separation* $\delta _ {1} := 𝔼 _ {0}[\log g _ {0}(Y _ {1})] - \sup _ {\theta _ {1} \in \Theta _ {1}}𝔼 _ {0}[\log f _ {1}(Y _ {1}, \theta _ {1})] \gt 0$ for every false model $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ (automatic when $\Theta _ {1}$ is compact and $\theta _ {1} \mapsto 𝔼 _ {0}[\log f _ {1}(Y _ {1}, \theta _ {1})]$ is continuous, by `hansen_2022_probabilitystatistics :: Theorem 10.2`, but *false* on non-closed parameter spaces: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $ℳ _ {1} = \lbrace\mathrm{N}(\theta _ {1}, 1) : \theta _ {1} \in (0, \infty)\rbrace$ has $0 \notin \Theta _ {1}$ so $ℳ _ {1} \notin \overline{ℳ}^{\ast}$, yet $\delta _ {1} = 0$, and against $ℳ _ {2} = \lbrace\mathrm{N}(\theta _ {2}, \sigma^{2}) : \theta _ {2} \in ℝ, \sigma^{2} \gt 0\rbrace$ ($K _ {2} = 2 \gt K _ {1} = 1$) the likelihood ratio built from the sup-likelihood over $ℳ _ {1}$ (the MLE on the open $\Theta _ {1}$ does not exist when $\overline{Y} \le 0$) satisfies $\mathrm{LR} \xrightarrow{d} Z _ {2}^{2} + (Z _ {1}^{-})^{2}$ with independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ and $Z _ {1}^{-} = \max(-Z _ {1}, 0)$, so AIC gives $\liminf _ {n}ℙ[\widehat{ℳ} = ℳ _ {1}] \ge \frac{1}{2}ℙ[\chi _ {1}^{2} \lt 2] \gt 0$, and BIC (any penalty with $c(n, 2) - c(n, 1) \to \infty$) selects $ℳ _ {1}$ with probability tending to 1, although $ℳ _ {1}$ does not contain the truth). To repair the printed proof's ${\alpha \gt 0}$ slip (note $c(n, K) = n/\log n = o(n)$ has $n^{-1+\alpha}c(n, K) \to +\infty$ for all ${\alpha \gt 0}$!), set $\alpha = 0$: fix $ℳ _ {2} \in \overline{ℳ}^{\ast}$ ($\theta _ {2,0} \in \Theta _ {2}$ with $f _ {2}(\cdot, \theta _ {2,0}) = g _ {0}$ a.e.) and any $ℳ _ {1} \notin \overline{ℳ}^{\ast}$. Then $n^{-1}\ell _ {2,n}(\widehat{\theta} _ {2}) \ge n^{-1}\ell _ {2,n}(\theta _ {2,0}) \xrightarrow{p} 𝔼 _ {0}[\log g _ {0}(Y _ {1})]$ while $n^{-1}\ell _ {1,n}(\widehat{\theta} _ {1}) \xrightarrow{p} 𝔼 _ {0}[\log g _ {0}(Y _ {1})] - \delta _ {1}$, so $n^{-1}\mathrm{LR} := 2n^{-1}(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \ge 2\delta _ {1} + o _ {p}(1)$. Since $c(n, K) = o(n)$ implies $n^{-1}(c(n, K _ {2}) - c(n, K _ {1})) \lt \delta _ {1}$ for all large $n$, $ℙ[\widehat{ℳ} = ℳ _ {1}] \le ℙ[\mathrm{IC} _ {1} \le \mathrm{IC} _ {2}] = ℙ[n^{-1}\mathrm{LR} \le n^{-1}(c(n, K _ {2}) - c(n, K _ {1}))] \le ℙ[n^{-1}\mathrm{LR} \lt \delta _ {1}] \to 0$. Summing over the finite set $\overline{ℳ} \setminus \overline{ℳ}^{\ast}$ yields $ℙ[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \le \sum _ {ℳ _ {1} \notin \overline{ℳ}^{\ast}}ℙ[\widehat{ℳ} = ℳ _ {1}] \to 0$.

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 570-570; proof lines 1703-1728; manuscript p. 884.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L85-L212). Proved: the result, given the limits of the normalized maximized likelihoods of the models. Not proved: that standard regularity conditions give these limits.
