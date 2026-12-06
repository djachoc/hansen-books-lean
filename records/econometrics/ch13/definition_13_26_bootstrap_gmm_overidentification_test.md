[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.26 bootstrap GMM overidentification test)

**Depends on:** Definition (13.26 recentered GMM bootstrap), Definition (13.21 GMM overidentification statistic)

**Statement.**
The bootstrap can be used to calculate the p-value of the GMM overidentification test. For the GMM estimator with an efficient weight matrix the standard overidentification test is the Hansen $J$ statistic

$$
    J=n \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right) .
$$

The recentered bootstrap analog is

$$
    J^{\ast \ast}=n\left(\bar{g} _ {n}^{\ast}\left(\widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}\right)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right)^{\prime} \widehat{\Omega}^{\ast-1}\left(\bar{g} _ {n}^{\ast}\left(\widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}\right)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right) .
$$

On each bootstrap sample $J^{\ast \ast}(b)$ is calculated and stored. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace J^{\ast \ast}(b)\gt S\right\rbrace .
$$

This bootstrap p-value is asymptotically valid since $J^{\ast \ast}$ satisfies the overidentified moment conditions.

**Note (printed slip).** In the bootstrap p-value formula, the indicator compares $J^{\ast \ast}(b)$ against $S$; read $J$, the sample Hansen overidentification statistic defined immediately above.

**Note (addendum).** Mathematical completion: Reading $J$ for $S$ in $p^{\ast} = B^{-1}\sum _ {b=1}^{B}\mathbb{1}\lbrace J^{\ast\ast}(b) \gt J\rbrace$ (as noted in the printed-slip note), conditional validity follows from the triangular-array CLT (`Theorem 6.4`): under `Assumption 12.2`, conditional on $𝒳 _ {n}$, $\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) := g _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$ ($i = 1, \dots, n$) are i.i.d. with $𝔼^{\ast}[\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}})] = 0$ and conditional covariance $\widehat{\Omega}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) = n^{-1}\sum _ {i=1}^{n}(g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}))(g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}))^{\prime} \xrightarrow{p} \Omega \gt 0$. Hence $\Omega^{-1/2}\sqrt{n}(\bar{g} _ {n}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})) \xrightarrow{d^{\ast}} \mathrm{N}(0, 𝑰 _ {\ell})$ in probability, and repeating the `Theorem 13.14` projection expansion yields $\sup _ {x \in ℝ}\vert ℙ^{\ast}(J^{\ast\ast} \le x \mid 𝒳 _ {n}) - G _ {\ell - k}(x)\vert \xrightarrow{p} 0$ ($\ell \gt k$). Thus as $n \to \infty$ and $B \to \infty$, $p^{\ast} \xrightarrow{d} \mathrm{Uniform}(0, 1)$ under $ℍ _ {0}$ (asymptotic size $\alpha$), while under fixed alternatives $𝔼[Ze] \notin \mathop{\mathrm{col}}\nolimits(𝑸)$, $J \xrightarrow{p} +\infty$ whereas $J^{\ast\ast}$ still converges conditionally to $\chi _ {\ell - k}^{2}(\Omega _ {\ast}^{-1})$, ensuring $p^{\ast} \xrightarrow{p} 0$ (consistency); using recentered $\widehat{\Omega}^{\ast} = n^{-1}\sum _ {i=1}^{n}\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast})\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast})^{\prime}$ further delivers an $O(n^{-1})$ size refinement under smooth Cramér conditions (Hall and Horowitz (1996, Theorem 2)).

**Note.** Section 13.26 Bootstrap for GMM. Source passage: Ch_13/Ch_13.md, lines 817-835; manuscript p. 433-434.

**Note (references).** (1) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)
