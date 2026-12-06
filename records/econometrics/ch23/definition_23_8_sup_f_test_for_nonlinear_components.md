[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.8 sup-F test for nonlinear components)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion)

**Statement.**
Identification can be tricky in nonlinear regression models. Suppose that

$$
    m(X, \theta)=X^{\prime} \beta+X(\gamma)^{\prime} \delta
$$

where $X(\gamma)$ is a function of $X$ and an unknown parameter $\gamma$. Examples for $X(\gamma)$ include the Box-Cox transformation and $X \mathbb{1}\lbrace X\gt\gamma\rbrace$. The latter arises in the Regression Kink and threshold regression models.

The model is linear when $\delta=0$. This is often a useful hypothesis (sub-model) to consider. For example, in the Card-Mas-Rothstein (2008) application this is the hypothesis of no tipping point which is the key issue explored in their paper.

In this section we consider tests of the hypothesis $ℍ _ {0}: \delta=0$. Under $ℍ _ {0}$ the model is $Y=X^{\prime} \beta+e$ and both $\delta$ and $\gamma$ have dropped out. This means that under $ℍ _ {0}$ the parameter $\gamma$ is not identified. This renders standard distribution theory invalid. When the truth is $\delta=0$ the NLLS estimator of $(\beta, \delta, \gamma)$ is not asymptotically normally distributed. Classical tests excessively over-reject $ℍ _ {0}$ if applied with conventional critical values.

To test the hypothesis a standard test is to reject for large values of the F statistic

$$
    \mathrm{F}=\frac{n\left(\widetilde{S} _ {n}-S _ {n}^{\ast}(\widehat{\gamma})\right)}{S _ {n}^{\ast}(\widehat{\gamma})}
$$

where $\widetilde{S} _ {n}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)^{2}$ and $\widehat{\beta}$ is the least squares coefficient from the regression of $Y$ on $X$. This is the difference between the error variance estimators based on estimates calculated under the null $\left(\widetilde{S} _ {n}\right)$ and alternative $\left(S _ {n}^{\ast}(\widehat{\gamma})\right)$.

The F statistic can be written as

$$
    \mathrm{F}=\max _ {\gamma} \mathrm{F} _ {n}(\gamma)=\mathrm{F} _ {n}(\widehat{\gamma})
$$

where

$$
    \mathrm{F} _ {n}(\gamma)=\frac{n\left(\widetilde{S} _ {n}-S _ {n}^{\ast}(\gamma)\right)}{S _ {n}^{\ast}(\gamma)} .
$$

The statistic $\mathrm{F} _ {n}(\gamma)$ is the classical F statistic for a test of $ℍ _ {0}: \delta=0$ when $\gamma$ is known. We can see from this representation that F is non-standard as it is the maximum over a potentially large number of statistics $\mathrm{F} _ {n}(\gamma)$.

**Note (addendum).** Mathematical completion: Restrict $\gamma$ to a compact trimmed parameter set $\Gamma$ on which the augmented design $[𝑿, 𝑿(\gamma)] \in ℝ^{n \times (k + d)}$ has full column rank $k + d$ and $S _ {n}^{\ast}(\gamma) \gt 0$ w.p.a. 1 (for threshold models on continuous $Q$, $\Gamma = [q _ {\tau}, q _ {1-\tau}]$ with $\tau \in (0, 1/2)$ is mandatory because the untrimmed supremum over $(Q _ {(1)}, Q _ {(n)})$ diverges in probability at rate $O(\log\log n)$ by Andrews (1993); for Box–Cox $\gamma = \lambda$, if $X _ {i}$ already appears linearly in $X _ {i}^{\prime}\beta$, the collinear point $\lambda = 1$ has a removable ${0}/0$ limit spanned by $X _ {i}\log X _ {i}$). Since $\widetilde{S} _ {n} \ge S _ {n}^{\ast}(\gamma) \gt 0$ and $\mathrm{F} _ {n}(\gamma) = n(\widetilde{S} _ {n}/S _ {n}^{\ast}(\gamma) - 1)$ is strictly decreasing in $S _ {n}^{\ast}(\gamma)$, $\mathrm{F} _ {n}(\gamma) \ge 0$ and $\sup _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) = \mathrm{F} _ {n}(\widehat{\gamma})$. Under $ℍ _ {0}: \delta = 0$ with i.i.d. observations, $𝔼[e _ {i} \mid X _ {i}] = 0$, conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2} \gt 0$, finite fourth moments, and empirical-process Donsker regularity of $\lbrace X(\gamma) : \gamma \in \Gamma\rbrace$, let $\widetilde{X} _ {i}(\gamma) := X _ {i}(\gamma) - 𝔼[X _ {i}(\gamma)X _ {i}^{\prime}] (𝔼[X _ {i}X _ {i}^{\prime}])^{-1}X _ {i}$ with $𝑲(\gamma _ {1}, \gamma _ {2}) := 𝔼[\widetilde{X} _ {i}(\gamma _ {1})\widetilde{X} _ {i}(\gamma _ {2})^{\prime}]$ ($𝑲(\gamma, \gamma) \gt 0$ on $\Gamma$). Then $s _ {n}(\gamma) := n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {i}(\gamma)e _ {i} \Rightarrow \sigma 𝑺(\gamma)$ in $\ell^{\infty}(\Gamma)^{d}$, a zero-mean Gaussian process with covariance kernel $𝑲(\gamma _ {1}, \gamma _ {2})$, and $\mathrm{F} _ {n}(\gamma) = \sigma^{-2}s _ {n}(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}s _ {n}(\gamma) + o _ {p}(1)$ uniformly on $\Gamma$, so the Continuous Mapping Theorem yields $\mathrm{F} = \sup _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) \xrightarrow{d} \sup _ {\gamma \in \Gamma}𝑺(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}𝑺(\gamma)$ (Davies (1977, 1987); Andrews and Ploberger (1994); Hansen (1996, Theorem 1)), which strictly stochastically dominates the pointwise $\chi _ {d}^{2}$ law whenever $\Vert 𝑲(\gamma, \gamma)^{-1/2}𝑺(\gamma)\Vert$ is not almost surely constant in $\gamma$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 397-407, 411-431; manuscript p. 784-785.

**Note (references).** (1) Andrews, Donald W. K. (1993): “Tests for parameter instability and structural change with unknown change point,” *Econometrica*, 61, 821-856. · [DOI 10.2307/2951764](https://doi.org/10.2307/2951764) (2) Andrews, Donald W. K. and Werner Ploberger (1994): “Optimal tests when a nuisance parameter is present only under the alternative,” *Econometrica,* 62, 1383-1414. · [DOI 10.2307/2951753](https://doi.org/10.2307/2951753) (3) Card, David, Alexandre Mas and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (4) Card, David, Alexandre Mas, and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (5) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690) (6) Davies, Robert B. (1987): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 74, 33-43. · [DOI 10.1093/biomet/74.1.33](https://doi.org/10.1093/biomet/74.1.33) (7) Hansen, Bruce E. (1996): “Inference when a nuisance parameter is not identified under the null hypothesis,” *Econometrica*, 64, 413-430. · [DOI 10.2307/2171789](https://doi.org/10.2307/2171789)
