[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.14

**Depends on:** Definition (10.19 percentile-t interval), Definition 10.2

**Regime.** Studentized sample and bootstrap statistics converge to the same continuous limit in (10.30) and (10.31).

**Delivers.** Asymptotic nominal coverage of the percentile-t interval.

**Statement.**
**Theorem 10.14** If (10.30) and (10.31) hold where $\xi$ is continuously distributed, then $ℙ\left[\theta \in C^{\mathrm{pt}}\right] \rightarrow 1-\alpha$ as $n \rightarrow \infty$.

**Proof.**
This motivates considering the broader situation where the sample and bootstrap t-ratios have the same asymptotic distribution but not necessarily normal. Thus assume that

$$
    \begin{gathered}
    T \underset{d}{\longrightarrow} \xi  \qquad (10.30)
    \end{gathered}
$$

$$
    \begin{gathered}
    T^{\ast} \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.31)
    \end{gathered}
$$

for some continuous distribution $\xi$. (10.31) implies that the quantiles of $T^{\ast}$ converge in probability to those of $\xi$, that is $q _ {\alpha}^{\ast} \xrightarrow[p]{ } q _ {\alpha}$ where $q _ {\alpha}$ is the $\alpha^{th}$ quantile of $\xi$. This and (10.30) imply

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pt}}\right] & =ℙ\left[\widehat{\theta}-s(\widehat{\theta}) q _ {1-\alpha / 2}^{\ast} \leq \theta \leq \widehat{\theta}-s(\widehat{\theta}) q _ {\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq T \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & \rightarrow ℙ\left[q _ {\alpha / 2} \leq \xi \leq q _ {1-\alpha / 2}\right] \cr
    & =1-\alpha .
    \end{aligned}
$$

Thus the percentile-t is asymptotically valid.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.14`): In addition to $T \xrightarrow{d} \xi$ and $T^\ast \xrightarrow{d^\ast} \xi$ with continuous CDF $F _ \xi(x) = ℙ(\xi \le x)$, assume: (i) $F _ \xi$ is **strictly increasing at $\xi _ {\alpha/2}$ and $\xi _ {1-\alpha/2}$** (van der Vaart (1998, Lemma 21.2)), (ii) $ℙ(s(\widehat{\theta}) \gt 0) \to 1$ (the bootstrap analogue $ℙ^\ast(s(\widehat{\theta}^\ast) \gt 0) \xrightarrow{p} 1$ is not needed once (10.31) is assumed), and (iii) $B = B _ n \to \infty$ if empirical quantiles over $B$ replications are used. Notice a major advantage of `Theorem 10.14` over `Theorem 10.13`: **$F _ \xi$ does NOT need to be symmetric around zero!** Indeed, by quantile consistency (van der Vaart (1998, Lemma 21.2) plus conditional DKW Massart (1990, Theorem 1) when $B _ n \to \infty$), $q _ {\alpha/2}^\ast \xrightarrow{p^\ast} \xi _ {\alpha/2}$ and $q _ {1-\alpha/2}^\ast \xrightarrow{p^\ast} \xi _ {1-\alpha/2}$; on the event $\lbrace s(\widehat{\theta}) \gt 0\rbrace$ (whose probability tends to ${1}$), $\theta \in C^{\mathrm{pt}} \iff \widehat{\theta} - s(\widehat{\theta})q _ {1-\alpha/2}^\ast \le \theta \le \widehat{\theta} - s(\widehat{\theta})q _ {\alpha/2}^\ast \iff q _ {\alpha/2}^\ast \le T \le q _ {1-\alpha/2}^\ast$, so ordinary Slutsky's theorem on $(T - q _ {\alpha/2}^\ast, T - q _ {1-\alpha/2}^\ast) \xrightarrow{d} (\xi - \xi _ {\alpha/2}, \xi - \xi _ {1-\alpha/2})$ and continuity of $F _ \xi$ give $ℙ(\theta \in C^{\mathrm{pt}}) \to ℙ(\xi _ {\alpha/2} \le \xi \le \xi _ {1-\alpha/2}) = F _ \xi(\xi _ {1-\alpha/2}) - F _ \xi(\xi _ {\alpha/2}) = (1 - \alpha/2) - \alpha/2 = 1 - \alpha$ for *any* continuous limit $\xi$ with strictly increasing quantiles.

**Note.** The argument is in the running text on working-copy lines 1072–1097. Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1099-1099; proof lines 1072-1097; manuscript p. 285.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1190-L1275)
