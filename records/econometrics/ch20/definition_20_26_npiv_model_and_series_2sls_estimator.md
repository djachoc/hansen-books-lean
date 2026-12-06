[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.26 NPIV model and series 2SLS estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The basic **nonparametric instrumental variables (NPIV)** model takes the form

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
    \qquad (20.34)
$$

where $Y, X$, and $Z$ are real valued. Here, $Z$ is an instrumental variable and $X$ an endogenous regressor.

In recent years there have been many papers in the econometrics literature examining the NPIV model, exploring identification, estimation, and inference. Many of these papers are mathematically advanced. Two important and accessible contributions are Newey and Powell (2003) and Horowitz (2011). Here we describe some of the primary results.

A series estimator approximates the function $m(x)$ with $m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K}$ as in (20.4). This leads to the series structural equation

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.35)
$$

where $X _ {K}=X _ {K}(X)$. For example, if a polynomial basis is used then $X _ {K}=\left(1, X, \ldots, X^{K-1}\right)$.

Since $X$ is endogenous so is the entire vector $X _ {K}$. Thus we need at least $K$ instrumental varibles. It is useful to consider the reduced form equation for $X$. A nonparametric specification is

$$
    \begin{aligned}
    X & =g(Z)+u \cr
    𝔼[u \mid Z] & =0 .
    \end{aligned}
$$

We can appropriate $g(z)$ by the series expansion

$$
    g(z) \simeq g _ {L}(z)=Z _ {L}(z)^{\prime} \gamma _ {L}
$$

where $Z _ {L}(z)$ is an $L \times 1$ vector of basis transformations and $\gamma _ {L}$ is an $L \times 1$ coefficient vector. For example, if a polynomial basis is used then $Z _ {L}(z)=\left(1, z, \ldots, z^{L-1}\right)$. Most of the literature for simplicity focuses on the case $L=K$, but this is not essential to the method.

If $L \geq K$ we can then use $Z _ {L}=Z _ {L}(Z)$ as instruments for $X _ {K}$. The 2SLS estimator $\widehat{\beta} _ {K, L}$ of $\beta _ {K}$ is

$$
    \widehat{\beta} _ {K, L}=\left(𝑿 _ {K}^{\prime} 𝒁 _ {L}\left(𝒁 _ {L}^{\prime} 𝒁 _ {L}\right)^{-1} 𝒁 _ {L}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒁 _ {L}\left(𝒁 _ {L}^{\prime} 𝒁 _ {L}\right)^{-1} 𝒁 _ {L}^{\prime} 𝒀\right) .
$$

The estimator of $m(x)$ is $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K, L}$. If $L\gt K$ the linear GMM estimator can be similarly defined.

One way to think about the choice of instruments is to realize that we are actually estimating reduced form equations for each element of $X _ {K}$. The reduced form system is

$$
    \begin{aligned}
    X _ {K} & =\Gamma _ {K}^{\prime} Z _ {L}+u _ {K} \cr
    \Gamma _ {K} & =𝔼\left[Z _ {L} Z _ {L}^{\prime}\right]^{-1} 𝔼\left[Z _ {L} X _ {K}^{\prime}\right] .
    \end{aligned}
$$

**Referenced equations:**

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: Unlike exogenous series OLS where $\beta _ {K}$ minimizes $𝔼[(Y - X _ {K}^{\prime}b)^{2}]$, in the NPIV approximating equation (20.35) $Y = X _ {K}^{\prime}\beta _ {K} + e _ {K}$ there are two distinct $\text{finite-}K$ pseudo-true objects when $m \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$: if one sets $m _ {K}(x) = X _ {K}(x)^{\prime}\beta _ {K}^{\text{proj}}$ for any fixed approximation $\beta _ {K}^{\text{proj}}$, then $e _ {K} = r _ {K}(X) + e$ has $𝔼[Z _ {L}e _ {K}] = 𝔼[Z _ {L}r _ {K}(X)] \ne 0$ in general; conversely, the population limit targeted by the series 2SLS estimator $\widehat{\beta} _ {K}$ ($L \ge K$) is the 2SLS pseudo-true vector $\beta _ {K}^{\text{2SLS}} := (\boldsymbol{\Gamma} _ {KL}^{\prime}𝑸 _ {ZL}^{-1}\boldsymbol{\Gamma} _ {KL})^{-1}\boldsymbol{\Gamma} _ {KL}^{\prime}𝑸 _ {ZL}^{-1}𝔼[Z _ {L}Y]$ where $𝑸 _ {ZL} := 𝔼[Z _ {L}Z _ {L}^{\prime}]$ and $\boldsymbol{\Gamma} _ {KL} := 𝔼[Z _ {L}X _ {K}^{\prime}]$ (note Hansen writes $\Gamma _ {K} = 𝔼[Z _ {L}Z _ {L}^{\prime}]^{-1}𝔼[Z _ {L}X _ {K}^{\prime}]$ as $L \times K$). Well-posedness of $\beta _ {K}^{\text{2SLS}}$ requires $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, $𝟎 \lt 𝑸 _ {ZL} \lt \infty$, the order condition $L \ge K$, and the $\text{finite-}K$ rank condition $\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Gamma} _ {KL}) = K$, while finite-sample existence of $\widehat{\beta} _ {K}$ requires $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {L}) = L$ and $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {L}^{\prime}𝑿 _ {K}) = K$ (Newey and Powell (2003); Darolles, Fan, Florens, and Renault (2011)).

**Note.** Defines the nonparametric instrumental variables (NPIV) structural model $Y = m(X) + e$ with $𝔼[e \mid Z] = 0$ in (20.34), the $K$-term structural series equation (20.35), the $L$-term instrument basis $Z _ L = Z _ L(Z)$ with $L \geq K$, the series 2SLS estimator $\widehat{\beta} _ {K, L}$ and $\widehat{m} _ K(x) = X _ K(x)^{\prime} \widehat{\beta} _ {K, L}$, and the population reduced-form projection system $X _ K = \Gamma _ K^{\prime} Z _ L + u _ K$. Section 20.26 Nonparametric Instrumental Variables Regression. Source passage: Ch_20/Ch_20.md, lines 839-893; manuscript p. 731.

**Note (references).** (1) Darolles, Serge, Yanqin Fan, Jean-Pierre Florens, and Eric Renault (2011): “Nonparametric instrumental regression,” *Econometrica*, 79, 1541-1565. · [DOI 10.3982/ecta6539](https://doi.org/10.3982/ecta6539) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662) (3) Newey, Whitney K. and James L. Powell (2003): “Instrumental variable estimation of nonparametric models,” *Econometrica*, 71, 1565-1578. · [DOI 10.1111/1468-0262.00459](https://doi.org/10.1111/1468-0262.00459)
