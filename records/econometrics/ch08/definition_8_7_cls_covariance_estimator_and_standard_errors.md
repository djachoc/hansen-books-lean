[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.7 CLS covariance estimator and standard errors)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Statement.**
The asymptotic covariance matrix $𝑽 _ {\text {cls }}$ may be estimated by replacing $𝑽 _ {\beta}$ with a consistent estimator such as $\widehat{𝑽} _ {\beta}$. A more efficient estimator can be obtained by using the restricted coefficient estimator which we now show. Given the constrained least squares squares residuals $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}$ we can estimate the matrix $\Omega=𝔼\left[X X^{\prime} e^{2}\right]$ by

$$
    \widetilde{\Omega}=\frac{1}{n-k+q} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}^{2} .
$$

Notice that we have used an adjusted degrees of freedom. This is an *ad hoc* adjustment designed to mimic that used for estimation of the error variance $\sigma^{2}$. The moment estimator of $𝑽 _ {\beta}$ is

$$
    \widetilde{𝑽} _ {\beta}=\widehat{𝑸} _ {X X}^{-1} \widetilde{\Omega} \widehat{𝑸} _ {X X}^{-1}
$$

and that for $𝑽 _ {\text {cls }}$ is

$$
    \begin{aligned}
    \widetilde{𝑽} _ {\mathrm{cls}} & =\widetilde{𝑽} _ {\beta}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} \cr
    & -\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑸} _ {𝒙 𝒙}^{-1} \cr
    & +\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} .
    \end{aligned}
$$

We can calculate standard errors for any linear combination $h^{\prime} \widetilde{\beta} _ {\text {cls }}$ such that $h$ does not lie in the range space of $𝑹$. A standard error for $h^{\prime} \widetilde{\beta}$ is

$$
    s\left(h^{\prime} \widetilde{\boldsymbol{\beta}} _ {\text {cls }}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\text {cls }} h\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n - k + q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (note that the second line of the $\widetilde{𝑽} _ {\mathrm{cls}}$ display prints lowercase $\widehat{𝑸} _ {𝒙𝒙}^{-1}$ for $\widehat{𝑸} _ {XX}^{-1}$). Setting $\widehat{𝑮} _ {0} := 𝑰 _ {k} - \widehat{𝑸} _ {XX}^{-1}𝑹(𝑹^{\prime}\widehat{𝑸} _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}$ expresses $\widetilde{𝑽} _ {\mathrm{cls}} = \widehat{𝑮} _ {0}\widetilde{𝑽} _ {\beta}\widehat{𝑮} _ {0}^{\prime}$ in symmetric sandwich form; since $\widetilde{\Omega} = (n - k + q)^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widetilde{e} _ {i}^{2} \ge 0$ is a nonnegative sum of outer products, $\widetilde{𝑽} _ {\beta} \ge 0$ and $\widetilde{𝑽} _ {\mathrm{cls}} \ge 0$ hold in every finite sample, guaranteeing $h^{\prime}\widetilde{𝑽} _ {\mathrm{cls}}h \ge 0$. Requiring $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$ is necessary for nondegenerate studentized inference because any $h = 𝑹\gamma \in \mathop{\mathrm{col}}\nolimits(𝑹)$ satisfies $h^{\prime}\widetilde{\beta} _ {\mathrm{cls}} = \gamma^{\prime}𝒄$ (deterministic) and $\widehat{𝑮} _ {0}^{\prime}h = 0$, giving $s(h^{\prime}\widetilde{\beta} _ {\mathrm{cls}}) = 0$ (whereas if $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$ and ${\Omega \gt 0}$, then $𝑮(𝑸 _ {XX})^{\prime}h \ne 0$ and $h^{\prime}𝑽 _ {\mathrm{cls}}h \gt 0$). Under `Assumption 7.2` and `Assumption 8.1`, $\widetilde{\beta} _ {\mathrm{cls}} \xrightarrow{p} \beta$ (`Theorem 8.8`) and $\widetilde{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widetilde{\beta} _ {\mathrm{cls}} - \beta)$ satisfy $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\vert\widetilde{e} _ {i}^{2} - e _ {i}^{2}\vert \le 2(\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{3}\vert e _ {i}\vert)\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta\Vert + (\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{4})\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta\Vert^{2} \xrightarrow{p} 0$ by Hölder's inequality and `Theorem 6.1`, so $\frac{n}{n - k + q} \to 1$ and `Theorem 6.6` yield $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widetilde{𝑽} _ {\mathrm{cls}} \xrightarrow{p} 𝑽 _ {\mathrm{cls}}$.

**Note.** Section 8.7 uses the regressor second-moment matrix and the CLS limit covariance given in Theorem 8.8. The chapter allows conditional heteroskedasticity. Section 8.7 Variance Estimation and Standard Errors. Source passage: Ch_08/Ch_08.md, lines 455-481; manuscript p. 205.
