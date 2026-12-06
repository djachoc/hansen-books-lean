[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.17 exact BC coverage)

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Regime.** Increasing transformation with the normal location shift in (10.21), ideal bootstrap quantiles.

**Delivers.** Exact coverage of the bias-corrected percentile interval.

**Statement.**
This shows that the BC interval (10.25) has exact coverage under the assumption (10.21).

**Referenced equations:**

$$
    C^{\mathrm{bc}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] . \qquad (10.25)
$$

$$
    Z=\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.21)
$$

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

**Proof.**
The construction of the BC interval is not intuitive. We now show that assumption (10.21) implies that the BC interval has exact coverage. (10.21) implies that

$$
    ℙ\left[\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \leq x\right]=\Phi(x) .
$$

Since the distribution is pivotal the result carries over to the bootstrap distribution

$$
    ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})+z _ {0} \leq x\right]=\Phi(x) . \qquad (10.26)
$$

Evaluating (10.26) at $x=z _ {0}$ we find $ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta}) \leq 0\right]=\Phi\left(z _ {0}\right)$ which implies $ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]=\Phi\left(z _ {0}\right)$. Inverting, we obtain

$$
    z _ {0}=\Phi^{-1}\left(ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]\right) \qquad (10.27)
$$

which is the probability limit of (10.23) as $B \rightarrow \infty$. Thus the unknown $z _ {0}$ is recoved by (10.23), and we can treat $z _ {0}$ as if it were known.

From (10.26) we deduce that

$$
    \begin{aligned}
    x(\alpha) & =\Phi\left(z _ {\alpha}+2 z _ {0}\right) \cr
    & \left.=ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta}) \leq z _ {\alpha}+z _ {0}\right)\right] \cr
    & =ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)\right] .
    \end{aligned}
$$

This equation shows that $\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)$ equals the $x(\alpha)^{th}$ bootstrap quantile. That is, $q _ {x(\alpha)}^{\ast}= \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)$. Hence we can write (10.25) as

$$
    C^{\mathrm{bc}}=\left[\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2}\right), \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right)\right] .
$$

It has coverage probability

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{bc}}\right] & =ℙ\left[\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2}\right) \leq \theta \leq \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right)\right] \cr
    & =ℙ\left[\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2} \leq \psi(\theta) \leq \psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[-z _ {\alpha / 2} \geq \psi(\widehat{\theta})-\psi(\theta)+z _ {0} \geq-z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[z _ {1-\alpha / 2} \geq Z \geq z _ {\alpha / 2}\right] \cr
    & =\Phi\left(z _ {1-\alpha / 2}\right)-\Phi\left(z _ {\alpha / 2}\right) \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the transformation $\psi(\theta)$. The fourth equality uses the model (10.21) and the fact $z _ {\alpha}=-z _ {1-\alpha}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 exact BC coverage)`): Just as in `Result (10.16 finite-sample percentile coverage)`, exact finite-sample validity of (10.26) requires: (i) a **parametric bootstrap** $Y _ i^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ {\widehat{\theta}}$ in a family $\lbrace F _ \theta : \theta \in \Theta\rbrace$ where $\psi(\widehat{\theta}) - \psi(\theta) + z _ 0 \sim \mathrm{N}(0, 1)$ holds identically for every $\theta \in \Theta$ (Efron (1982, Section 10.7)), whereas under the discrete nonparametric bootstrap (10.26) holds up to Edgeworth error as $n \to \infty$; (ii) $\psi : \Theta \to ℝ$ is a strictly increasing bijection onto all of $ℝ$ (surjectivity onto $ℝ$ is required in lines 902–905 so $\psi^{-1}(\psi(\widehat{\theta}) + z _ 0 + z _ \alpha)$ is well-defined for every $\widehat{\theta} \in \Theta$ and $\alpha \in (0, 1)$!); and (iii) evaluation in the ideal bootstrap limit $B = \infty$ so $p^\ast = ℙ^\ast(\widehat{\theta}^\ast \le \widehat{\theta}) = \Phi(z _ 0)$ exactly (for finite $B$, $\Phi^{-1}(p^\ast) - z _ 0 = O _ {p^\ast}(B^{-1/2})$ by the delta method on `Procedure (10.6 nonparametric bootstrap)`).

**Note.** The argument is in the running text on working-copy lines 872–921. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 922-922; proof lines 872-921; manuscript p. 281.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L452-L473)
