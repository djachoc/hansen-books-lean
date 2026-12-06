[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.11 fuzzy RDD estimator)

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.10 fuzzy regression discontinuity)

**Statement.**
As displayed in (21.2) the LL estimator of the discontinuity $m(c+)-m(c-)$ is obtained by local linear regression of $Y$ on $X$ on the two sides of the cut-off, leading to

$$
    \widehat{m}(c+)-\widehat{m}(c-)=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1} .
$$

Similarly, a LL estimator $\widehat{p}(c+)-\widehat{p}(c-)$ of the discontinuity $p(c+)-p(c-)$ can obtained by local linear regression of $Y$ on $D$ on the two sides of the cut-off. Dividing we obtain the estimator of the conditional ATE

$$
    \widehat{\theta}=\frac{\widehat{m}(c+)-\widehat{m}(c-)}{\widehat{p}(c+)-\widehat{p}(c-)} . \qquad (21.7)
$$

This generalizes the sharp RDD estimator, for in that case $p(c+)-p(c-)=1$.

**Referenced equations:**

$$
    \widehat{\theta}=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1}=\widehat{m}(c+)-\widehat{m}(c-) . \qquad (21.2)
$$

**Note (printed slip).** The description of $\widehat{p}(c+)-\widehat{p}(c-)$ prints 'local linear regression of $Y$ on $D$ on the two sides of the cut-off'; read 'local linear regression of $D$ on $X$ on the two sides of the cut-off', since $p(x)=ℙ[D=1 \mid X=x]$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (21.7) requires nonsingular one-sided LL Gram matrices on both sides of $c$ and a nonzero estimated first-stage jump $\widehat{\tau} _ {D} := \widehat{p}(c+) - \widehat{p}(c-) \ne 0$ (which holds w.p.a. 1 when $\tau _ {D} := p(c+) - p(c-) \ne 0$, $h \to 0$, and $nh \to \infty$, whereas local-to-zero jumps $\tau _ {D} = O((nh)^{-1/2})$ induce weak-IV bimodal/Cauchy ratio behavior as in Section 12.36). When the same kernel $K$ and bandwidth $h$ are used for $\widehat{m}$ and $\widehat{p}$, (21.7) is algebraically identical to kernel-weighted local 2SLS of $Y _ {i}$ on $D _ {i}$ instrumented by $T _ {i} := \mathbb{1}\lbrace X _ {i} \ge c\rbrace$ with controls $(1, X _ {i} - c, (X _ {i} - c)T _ {i})$ and weights $K((X _ {i} - c)/h)$ (Imbens and Lemieux (2008, Section 4.2)). Writing $\widehat{\tau} _ {Y} := \widehat{m}(c+) - \widehat{m}(c-)$, $\theta _ {\mathrm{F}} := (m(c+) - m(c-))/\tau _ {D}$, and structural error $U _ {i} := Y _ {i} - \theta _ {\mathrm{F}}D _ {i}$, the identity $\widehat{\theta} - \theta _ {\mathrm{F}} = (\widehat{\tau} _ {Y} - \theta _ {\mathrm{F}}\widehat{\tau} _ {D})/\widehat{\tau} _ {D}$ together with the bivariate boundary CLT, `Theorem 6.7`, and Delta Method (`Theorem 6.8`) under `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` regularity on $(Y _ {i}, D _ {i}, X _ {i})$ yields $\sqrt{nh}(\widehat{\theta} - \theta _ {\mathrm{F}} - B _ {\mathrm{F},n}) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{R _ {K}^{\ast}}{\tau _ {D}^{2}}(\frac{\sigma _ {U}^{2}(c+)}{f(c+)} + \frac{\sigma _ {U}^{2}(c-)}{f(c-)})\bigr)$, where $B _ {\mathrm{F},n} = \frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2\tau _ {D}}[(m^{\prime\prime}(c+) - m^{\prime\prime}(c-)) - \theta _ {\mathrm{F}}(p^{\prime\prime}(c+) - p^{\prime\prime}(c-))]$ and $\sigma _ {U}^{2}(x) = \mathop{\mathrm{var}}\nolimits(Y - \theta _ {\mathrm{F}}D \mid X = x) = \sigma _ {Y}^{2}(x) - 2\theta _ {\mathrm{F}}\mathop{\mathrm{cov}}\nolimits(Y, D \mid X = x) + \theta _ {\mathrm{F}}^{2}p(x)(1 - p(x))$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 3)). Note that Section 21.11's simplified standard error $s(\widehat{\tau} _ {Y})/\vert\widehat{\tau} _ {D}\vert$ treats $\widehat{\tau} _ {D}$ as nonrandom and omits $-2\theta _ {\mathrm{F}}\mathop{\mathrm{cov}}\nolimits(Y, D \mid X = c\pm) + \theta _ {\mathrm{F}}^{2}p(c\pm)(1 - p(c\pm))$, so it is asymptotically valid only under the null $\theta _ {\mathrm{F}} = 0$; general inference replaces $\widetilde{e} _ {i}$ in `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)` by $\widetilde{e} _ {Y,i} - \widehat{\theta}\widetilde{e} _ {D,i}$ before dividing by $\vert\widehat{\tau} _ {D}\vert$.

**Note.** Section 21.11 Estimation of FRD. Source passage: Ch_21/Ch_21.md, lines 331-343; manuscript p. 757.

**Note (references).** (1) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183) (2) Imbens, Guido W., and Thomas Lemieux (2008): “Regression discontinuity designs: A guide to practice,” *Journal of Econometrics*, 142, 615-635. · [DOI 10.1016/j.jeconom.2007.05.001](https://doi.org/10.1016/j.jeconom.2007.05.001)
