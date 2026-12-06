[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.19

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Definition (12.37 Bekker many-instrument asymptotic specification), Result (Markov's Inequality (standard form) B.36)

**Regime.** independent observations in model (12.73) under conditional homoskedasticity (12.74), bounded fourth moments (12.75), proportional instrument count ell/n -> alpha in [0, 1) (12.76), and signal convergence (12.77)

**Delivers.** inconsistency limits of OLS and 2SLS (beta + (H + alpha Sigma_22)^{-1} alpha Sigma\_{2e}) and consistency of LIML (beta_hat_liml ->\_p beta)

**Statement.**
**Theorem 12.19** In model (12.73), under assumptions (12.74), (12.75) and (12.76), then as $n \rightarrow \infty$.

$$
    \begin{aligned}
    & \widehat{\beta} _ {\mathrm{ols}} \underset{p}{\longrightarrow} \beta+\left(𝑯+\Sigma _ {22}\right)^{-1} \Sigma _ {2 e} \cr
    & \widehat{\beta} _ {2 \mathrm{sls}} \underset{p}{\longrightarrow} \beta+\left(𝑯+\alpha \Sigma _ {22}\right)^{-1} \alpha \Sigma _ {2 e} \cr
    & \widehat{\beta} _ {\mathrm{liml}} \underset{p}{\longrightarrow} \beta .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e  \qquad (12.73)\cr
    & X=\Gamma^{\prime} Z+u _ {2}
    \end{aligned}
$$

$$
    𝔼\left[u u^{\prime} \mid Z\right]=\Sigma=\left[\begin{array}{cc}
    \Sigma _ {11} & \Sigma _ {12} \cr
    \Sigma _ {21} & \Sigma _ {22}
    \end{array}\right] . \qquad (12.74)
$$

$$
    𝔼\left[\Vert u\Vert^{4} \mid Z\right] \leq B\lt\infty . \qquad (12.75)
$$

$$
    \frac{\ell}{n} \longrightarrow \alpha . \qquad (12.76)
$$

$$
    \frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma \underset{p}{\longrightarrow} 𝑯 \qquad (12.77)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
As a baseline it is useful to examine the behavior of the least squares estimator of $\beta$. First, observe that the variance of $\mathop{\mathrm{vec}}\nolimits\left(n^{-1} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {i}^{\prime}\right)$, conditional on $𝒁$, is

$$
    \Sigma \otimes n^{-2} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma \underset{p}{\longrightarrow} 0
$$

by (12.77). Thus it converges in probability to zero:

$$
    n^{-1} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {i}^{\prime} \underset{p}{\longrightarrow} 0 . \qquad (12.78)
$$

Combined with (12.77) and the WLLN we find

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} e _ {i}=\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} e _ {i}+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} e _ {i} \underset{p}{\longrightarrow} \Sigma _ {2 e}
$$

and

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} Z _ {i}^{\prime} \Gamma+\frac{1}{n} \sum _ {i=1}^{n} \Gamma^{\prime} Z _ {i} u _ {2 i}^{\prime}+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} Z _ {i}^{\prime} \Gamma+\frac{1}{n} \sum _ {i=1}^{n} u _ {2 i} u _ {2 i}^{\prime} \underset{p}{\rightarrow} 𝑯+\Sigma _ {22} .
$$

Hence

$$
    \widehat{\beta} _ {\text {ols }}=\beta+\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) \xrightarrow[p]{ } \beta+\left(𝑯+\Sigma _ {22}\right)^{-1} \Sigma _ {2 e} .
$$

Thus least squares is inconsistent for $\beta$.

Now consider the 2SLS estimator. In matrix notation, setting $𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$,

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆\right) \cr
    & =\left(\frac{1}{n} \bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \bar{\Gamma}+\frac{1}{n} \bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒖 _ {2}+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝒁 \bar{\Gamma}+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {2}\right)^{-1}\left(\frac{1}{n} \Gamma^{\prime} 𝒁^{\prime} 𝒆+\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒆\right) . \qquad (12.79)
    \end{aligned}
$$

In the expression on the right-side of (12.79) several of the components have been examined in (12.77) and (12.78). We now examine the remaining components $\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒆$ and $\frac{1}{n} 𝒖 _ {2}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {2}$ which are sub-components of the matrix $\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖$. Take the $j k^{t h}$ element $\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k}$.

First, take its expectation. We have (given under the conditional homoskedasticity assumption (12.74))

$$
    𝔼\left[\left.\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k} \right\rvert\thinspace 𝒁\right]=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝔼\left[𝑷 _ {𝒁} 𝒖 _ {𝒌} 𝒖 _ {j}^{\prime} \mid 𝒁\right]\right)=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right) \Sigma _ {j k}=\frac{\ell}{n} \Sigma _ {j k} \rightarrow \alpha \Sigma _ {j k} \qquad (12.80)
$$

using $\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right)=\ell$.

Second, we calculate its variance which is a more cumbersome exercise. Let $P _ {i m}=Z _ {i}^{\prime}\left(𝒁^{\prime} 𝒁\right)^{-1} Z _ {m}$ be the $i m^{t h}$ element of $𝑷 _ {𝒁}$. Then $𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k}=\sum _ {i=1}^{n} \sum _ {m=1}^{n} u _ {j i} u _ {k m} P _ {i m}$. The matrix $𝑷 _ {𝒁}$ is idempotent. It therefore has the properties $\sum _ {i=1}^{n} P _ {i i}=\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {𝒁}\right)=\ell$ and $0 \leq P _ {i i} \leq 1$. The property $𝑷 _ {𝒁} 𝑷 _ {𝒁}=𝑷 _ {𝒁}$ also implies $\sum _ {m=1}^{n} P _ {i m}^{2}=P _ {i i}$. Then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\left.\frac{1}{n} 𝒖 _ {j}^{\prime} 𝑷 _ {𝒁} 𝒖 _ {k} \right\rvert\thinspace 𝒁\right] & =\frac{1}{n^{2}} 𝔼\left[\sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n}\left(u _ {j i} u _ {k m}-𝔼\left[u _ {j i} u _ {k m}\right] \mathbb{1}\lbrace i=m\rbrace\right) P _ {i m} \mid 𝒁\right]^{2} \cr
    & =\frac{1}{n^{2}} 𝔼\left[\sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n} \mkern0mu \sum _ {q=1}^{n} \mkern0mu \sum _ {r=1}^{n}\left(u _ {j i} u _ {k m}-\Sigma _ {j k} \mathbb{1}\lbrace i=m\rbrace\right) P _ {i m}\left(u _ {j q} u _ {k r}-\Sigma _ {j k} \mathbb{1}\lbrace q=r\rbrace\right) P _ {q r}\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} 𝔼\left[\left(u _ {j i} u _ {k i}-\Sigma _ {j k}\right)^{2}\right] P _ {i i}^{2} \cr
    & +\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {m \neq i} 𝔼\left[u _ {j i}^{2} \mkern0mu u _ {k m}^{2}\right] P _ {i m}^{2}+\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {m \neq i} 𝔼\left[u _ {j i} u _ {k m} u _ {j m} u _ {k i}\right] P _ {i m}^{2} \cr
    & \leq \frac{B}{n^{2}}\left(\sum _ {i=1}^{n} \mkern0mu P _ {i i}^{2}+2 \sum _ {i=1}^{n} \mkern0mu \sum _ {m=1}^{n} \mkern0mu P _ {i m}^{2}\right) \cr
    & \leq \frac{3 B}{n^{2}} \sum _ {i=1}^{n} P _ {i i} \cr
    & =3 B \frac{\ell}{n^{2}} \rightarrow 0 .
    \end{aligned}
$$

The third equality holds because the remaining cross-products have zero expectation as the observations are independent and the errors have zero mean. The first inequality is (12.75). The second uses $P _ {i i}^{2} \leq P _ {i i}$ and $\sum _ {m=1}^{n} P _ {i m}^{2}=P _ {i i}$. The final equality is $\sum _ {i=1}^{n} P _ {i i}=\ell$.

Using (12.76), (12.80), Markov's inequality (B.36), and combining across all $j$ and $k$ we deduce that

$$
    \frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \underset{p}{\longrightarrow} \alpha \Sigma . \qquad (12.81)
$$

Returning to the 2SLS estimator (12.79) and combining (12.77), (12.78), and (12.81), we find

$$
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta \xrightarrow[p]{ }\left(𝑯+\alpha \Sigma _ {22}\right)^{-1} \alpha \Sigma _ {2 e} .
$$

Thus 2SLS is also inconsistent for $\beta$. The limit, however, depends on the magnitude of $\alpha$.

We finally examine the LIML estimator. (12.81) implies

$$
    \frac{1}{n} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀=\frac{1}{n} 𝒖^{\prime} 𝒖-\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \xrightarrow[p]{ }(1-\alpha) \Sigma .
$$

Similarly

$$
    \begin{aligned}
    \frac{1}{n} 𝒀^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 & =\bar{\beta}^{\prime} \Gamma^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right) \Gamma \bar{\beta}+\bar{\beta}^{\prime} \Gamma^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝒖\right)+\left(\frac{1}{n} 𝒖^{\prime} 𝒁\right) \Gamma \bar{\beta}+\frac{1}{n} 𝒖^{\prime} 𝑷 _ {𝒁} 𝒖 \cr
    & \underset{d}{\longrightarrow} \bar{\beta}^{\prime} 𝑯 \bar{\beta}+\alpha \Sigma .
    \end{aligned}
$$

Hence

$$
    \widehat{\mu}=\min _ {\gamma} \frac{\gamma^{\prime} 𝒀^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 \gamma}{\gamma^{\prime} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀 \gamma} \underset{d}{\longrightarrow} \min _ {\gamma} \frac{\gamma^{\prime}\left(\bar{\beta}^{\prime} 𝑯 \bar{\beta}+\alpha \Sigma\right) \gamma}{\gamma^{\prime}(1-\alpha) \Sigma \gamma}=\frac{\alpha}{1-\alpha}
$$

and

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{liml}}-\beta & =\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-\widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(𝑯+\alpha \Sigma _ {22}-\frac{\alpha}{1-\alpha}(1-\alpha) \Sigma _ {22}\right)^{-1}\left(\alpha \Sigma _ {2 e}-\frac{\alpha}{1-\alpha}(1-\alpha) \Sigma _ {2 e}\right) \cr
    & =𝑯^{-1} 0 \cr
    & =0 .
    \end{aligned}
$$

Thus LIML is consistent for $\beta$, unlike 2SLS.

We state these results formally.

**Note (addendum).** Mathematical completion: **Omitted hypotheses in the printed theorem statement** (Bekker (1994, Theorem 1); Chao and Swanson (2005, Theorem 2.1)): In addition to (12.74), (12.75), and (12.76), `Theorem 12.19` requires: (i) the signal convergence condition **(12.77)** ($n^{-1}\sum _ {i=1}^{n}\Gamma^{\prime}Z _ {i}Z _ {i}^{\prime}\Gamma \xrightarrow{p} 𝑯 \gt 0$, omitted from the theorem header even though $𝑯$ appears in the limits!); (ii) **$\alpha \in [0, 1)$** (strictly less than ${1}$: counterexample at $\alpha = 1$ with $\ell = n$ and invertible $𝒁 \in ℝ^{n \times n}$—then $𝑷 _ {𝒁} = 𝑰 _ {n}$ and $𝑴 _ {𝒁} = 0$, so $\widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{ols}} \xrightarrow{p} \beta + (𝑯 + \Sigma _ {22})^{-1}\Sigma _ {2e}$ matches the $\alpha = 1$ formula, whereas $\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \equiv 0$ leaves $\widehat{\beta} _ {\mathrm{liml}}$ completely undefined!); (iii) row independence of $u _ {1}, \dots, u _ {n}$ *conditional on the full instrument matrix* $𝒁$ with **$𝔼[u _ {i} \mid 𝒁] = 0$** (strict conditional mean independence given $𝒁$, used in both (12.78) and the off-diagonal cross-product cancellation in the variance of $n^{-1}𝒖 _ {j}^{\prime}𝑷 _ {𝒁}𝒖 _ {k}$!), $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$ w.p.a. 1 (so $\mathop{\mathrm{tr}}\nolimits(𝑷 _ {𝒁}) = \ell$), and **${\Sigma \gt 0}$** (so $(1 - \alpha)\Sigma \gt 0$ in the LIML denominator!). Also note two minor typography slips in the proof: in (12.79), read $\Gamma$ in place of $\bar{\Gamma}$ (there is no $X _ {1}$ in (12.73)), and in the LIML displays read $\overrightarrow{𝒀}$ for $𝒀$ and $\xrightarrow{p}$ for $\xrightarrow{d}$ (convergence in distribution to a constant equals convergence in probability by `hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`). Complete verification of three subtle steps in the proof: (1) In the conditional variance bound for $n^{-1}𝒖 _ {j}^{\prime}𝑷 _ {𝒁}𝒖 _ {k}$, under (12.75) ($𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$), `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼[(u _ {ji}u _ {ki} - \Sigma _ {jk})^{2} \mid 𝒁] \le 𝔼[u _ {ji}^{2}u _ {ki}^{2} \mid 𝒁] \le 𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$ and for $m \neq i$, $\vert 𝔼[u _ {ji}u _ {km}u _ {jm}u _ {ki} \mid 𝒁]\vert = \vert 𝔼[u _ {ji}u _ {ki} \mid 𝒁]𝔼[u _ {jm}u _ {km} \mid 𝒁]\vert = \Sigma _ {jk}^{2} \le \Sigma _ {jj}\Sigma _ {kk} \le B$ while $𝔼[u _ {ji}^{2}u _ {km}^{2} \mid 𝒁] = \Sigma _ {jj}\Sigma _ {kk} \le B$ (since $(𝔼[\Vert u _ {i}\Vert^{2} \mid 𝒁])^{2} \le 𝔼[\Vert u _ {i}\Vert^{4} \mid 𝒁] \le B$ by Jensen's inequality), justifying the factor $3B(\ell/n^{2}) \to 0$; Chebyshev / Markov conditional on $𝒁$ (`Result (Markov's Inequality (standard form) B.36)`) plus the law of iterated expectations (`Theorem 2.1`) applied to the conditional probabilities, whose bound $3B\ell/(n^{2}\epsilon^{2})$ is non-random, then yields unconditional convergence in probability (12.81)! (2) For the LIML minimum eigenvalue limit, write $\bar{\beta} := [\beta, 𝑰 _ {k}] \in ℝ^{k \times (1 + k)}$ so $\overrightarrow{𝒀} = [𝒀, 𝑿] = 𝒁\Gamma\bar{\beta} + 𝒖$. For any $\gamma = (\gamma _ {1}, \gamma _ {2}^{\prime})^{\prime} \in ℝ^{1 + k} \setminus \lbrace0\rbrace$, since $𝑯 \gt 0$ and $(1 - \alpha)\Sigma \gt 0$, we have $\frac{\gamma^{\prime}(\bar{\beta}^{\prime}𝑯\bar{\beta} + \alpha\Sigma)\gamma}{\gamma^{\prime}(1 - \alpha)\Sigma\gamma} = \frac{\alpha}{1 - \alpha} + \frac{\Vert 𝑯^{1/2}(\gamma _ {1}\beta + \gamma _ {2})\Vert^{2}}{(1 - \alpha)\gamma^{\prime}\Sigma\gamma} \ge \frac{\alpha}{1 - \alpha}$, with equality attained at $\gamma _ {0} = (1, -\beta^{\prime})^{\prime} \neq 0$ (where $\bar{\beta}\gamma _ {0} = \beta - \beta = 0$); Weyl/perturbation continuity of the minimum generalized eigenvalue (`Horn and Johnson (2012, Corollary 6.3.8)`) yields $\widehat{\mu} \xrightarrow{p} \frac{\alpha}{1 - \alpha}$! (3) *Fragility of LIML under heteroskedastic many instruments* (Chao and Swanson (2005, Section 3); Hausman, Newey, Woutersen, Chao, and Swanson (2012, Section 2)): If conditional homoskedasticity (12.74) fails so $𝔼[u _ {i}u _ {i}^{\prime} \mid 𝒁] = \Sigma _ {i}$ covaries with instrument leverage $P _ {i i}$, then $n^{-1}𝒖^{\prime}𝑷 _ {𝒁}𝒖 \approx n^{-1}\sum _ {i=1}^{n}P _ {ii}\Sigma _ {i}$ is no longer proportional to $n^{-1}𝒖^{\prime}𝑴 _ {𝒁}𝒖 \approx n^{-1}\sum _ {i=1}^{n}(1 - P _ {ii})\Sigma _ {i}$, rendering *both* 2SLS and LIML inconsistent while leave-one-out JIVE / HFUL estimators (`Definition (12.14 split-sample IV and jackknife IV estimators)`) remain consistent!

**Note.** The derivations of the probability limits for OLS, 2SLS, and LIML precede the theorem box in Section 12.37. In addition to (12.74)-(12.76) named in the theorem header, the probability limits and proof also maintain condition (12.77) ($n^{-1}\sum _ {i=1}^n \Gamma' Z _ i Z _ i' \Gamma \xrightarrow{p} 𝑯 \gt 0$), which defines $𝑯$. Section 12.37 Many Instruments. Source passage: Ch_12/Ch_12.md, lines 2952-2960; proof lines 2835-2950; manuscript p. 392.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Chao, John C. and Norman R. Swanson (2005): “Consistent estimation with a large number of weak instruments,” *Econometrica*, 73, 1673-1692. · [DOI 10.1111/j.1468-0262.2005.00632.x](https://doi.org/10.1111/j.1468-0262.2005.00632.x) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Hausman, Jerry A., Whitney K. Newey, Tiemen Woutersen, John C. Chao, and Norman R. Swanson (2012): “Instrumental variable estimation with heteroskedasticity and many instruments,” *Quantitative Economics*, 3, 211-255. · [DOI 10.3982/qe89](https://doi.org/10.3982/qe89) (5) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/BekkerLimits.lean#L17-L167)
