[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.18

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Definition (12.36 Staiger-Stock local-to-zero weak instrument specification)

**Regime.** i.i.d. weak-instrument asymptotics Gamma = n^{-1/2} C in (12.71) with Q_Z = E[ZZ'] > 0, E[uu'] = Sigma > 0, and CLT n^{-1/2} sum Z_i u_i' ->\_d xi = [xi_1, xi_2]

**Delivers.** inconsistency of OLS and non-normal random limiting distributions for 2SLS (12.72) and LIML under weak instruments

**Statement.**
**Theorem 12.18** Under (12.71),

$$
    \begin{gathered}
    \widehat{\beta} _ {\mathrm{ols}}-\beta \underset{p}{\longrightarrow} \Sigma _ {22}^{-1} \Sigma _ {2 e} \cr
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta \underset{d}{\longrightarrow}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)\right)^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}
    \end{gathered}
$$

and

$$
    \begin{aligned}
    & \widehat{\beta} _ {\mathrm{liml}}-\beta \underset{d}{\longrightarrow}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)-\mu^{\ast} \Sigma _ {22}\right)^{-1} \cr
    & \times\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}-\mu^{\ast} \boldsymbol{\Sigma} _ {2 e}\right)
    \end{aligned}
$$

where

$$
    \mu^{\ast}=\min _ {\gamma} \frac{\gamma^{\prime}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \gamma}{\gamma^{\prime} \Sigma \gamma}
$$

and $\bar{\beta}=\left[\beta, 𝑰 _ {k}\right]$.

**Referenced equations:**

$$
    \Gamma=n^{-1 / 2} 𝑪 \qquad (12.71)
$$

**Proof.**
We now derive the asymptotic distribution of the least squares, 2SLS, and LIML estimators under the local-to-unity assumption (12.71).

The least squares estimator satisfies

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{ols}}-\beta & =\left(n^{-1} 𝑿^{\prime} 𝑿\right)^{-1}\left(n^{-1} 𝑿^{\prime} 𝒆\right) \cr
    & =\left(n^{-1} 𝑼 _ {2}^{\prime} 𝑼 _ {2}\right)^{-1}\left(n^{-1} 𝑼 _ {2}^{\prime} 𝒆\right)+o _ {p}(1) \cr
    & \xrightarrow[p]{ } \Sigma _ {22}^{-1} \Sigma _ {2 e} .
    \end{aligned}
$$

Thus the least squares estimator is inconsistent for $\beta$.

To examine the 2SLS estimator, by the central limit theorem

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} u _ {i}^{\prime} \underset{d}{\longrightarrow} \xi=\left[\xi _ {1}, \xi _ {2}\right]
$$

where

$$
    \mathop{\mathrm{vec}}\nolimits(\xi) \sim \mathrm{N}\left(0, 𝔼\left[u u^{\prime} \otimes Z Z^{\prime}\right]\right) .
$$

This implies

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆 \underset{d}{\longrightarrow} \xi _ {e}=\xi \gamma .
$$

We also find that

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑿=\frac{1}{n} 𝒁^{\prime} 𝒁 𝑪+\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑼 _ {2} \underset{d}{\longrightarrow} 𝑸 _ {Z} 𝑪+\xi _ {2} .
$$

Thus

$$
    𝑿^{\prime} 𝑷 _ {𝒁} 𝑿=\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑿\right) \xrightarrow[d]{ }\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)
$$

and

$$
    𝑿^{\prime} 𝑷 _ {𝒁} 𝒆=\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) \xrightarrow[d]{ }\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e} .
$$

We find that the 2SLS estimator has the asymptotic distribution

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta & =\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)\right)^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e} . \qquad (12.72)
    \end{aligned}
$$

As in the case of complete identification failure we find that $\widehat{\beta} _ {2 \text { sls }}$ is inconsistent for $\beta$, it is asymptotically random, and its asymptotic distribution is non-normal. The distortion is affected by the coefficient $𝑪$. As $\Vert 𝑪\Vert \rightarrow \infty$ the distribution in (12.72) converges in probability to zero suggesting that $\widehat{\beta} _ {2 \text { sls }}$ is consistent for $\beta$. This corresponds to the classic "strong identification" context.

Now consider the LIML estimator. The reduced form is $\overrightarrow{𝒀}=𝒁 \Pi+𝑼$. This implies $𝑴 _ {𝒁} \overrightarrow{𝒀}=𝑴 _ {𝒁} 𝑼$ and by standard asymptotic theory

$$
    \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀}=\frac{1}{n} 𝑼^{\prime} 𝑴 _ {𝒁} 𝑼 \xrightarrow[p]{ } \Sigma=𝔼\left[u u^{\prime}\right] .
$$

Define $\bar{\beta}=\left[\beta, 𝑰 _ {k}\right]$ so that the reduced form coefficients equal $\Pi=[\boldsymbol{\Gamma} \beta, \boldsymbol{\Gamma}]=n^{-1 / 2} 𝑪 \bar{\beta}$. Then

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} \overrightarrow{𝒀}=\frac{1}{n} 𝒁^{\prime} 𝒁 𝑪 \bar{\beta}+\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑼 \underset{d}{\longrightarrow} 𝑸 _ {Z} 𝑪 \bar{\beta}+\xi
$$

and

$$
    \overrightarrow{𝒀}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \overrightarrow{𝒀} \underset{d}{\longrightarrow}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \text {. }
$$

This allows us to calculate that by the continuous mapping theorem

$$
    \begin{aligned}
    n \widehat{\mu} & =\min _ {\boldsymbol{\gamma}} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \cr
    & \underset{d}{\longrightarrow} \min _ {\gamma} \frac{\gamma^{\prime}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \gamma}{\gamma^{\prime} \Sigma \gamma} \cr
    & =\mu^{\ast}
    \end{aligned}
$$

say, which is a function of $\xi$ and thus random. We deduce that the asymptotic distribution of the LIML estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{liml}}-\beta & =\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-n \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-n \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)-\mu^{\ast} \Sigma _ {22}\right)^{-1}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}-\mu^{\ast} \Sigma _ {2 e}\right) .
    \end{aligned}
$$

Similarly to 2SLS, the LIML estimator is inconsistent for $\beta$, is asymptotically random, and non-normally distributed.

We summarize.

**Note (printed slip).** The opening sentence of the derivation refers to 'the local-to-unity assumption (12.71)'; read 'the local-to-zero assumption (12.71)'.

**Note (addendum).** Mathematical completion: State exact `Mathlib` hypotheses for the Staiger and Stock (1997, Theorem 1) triangular array $(Y _ {ni}, X _ {ni}, Z _ {i}) _ {1 \le i \le n}$ under (12.71) ($\ell \ge k \ge 1$): assume $(u _ {i}, Z _ {i}) _ {i \ge 1}$ are i.i.d. with $u _ {i} = (u _ {1i}, u _ {2i}^{\prime})^{\prime} \in ℝ^{1 + k}$, $𝔼[Z _ {i}u _ {i}^{\prime}] = 0$, $𝔼\Vert u\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼[\Vert Z\Vert^{2}\Vert u\Vert^{2}] \lt \infty$ (implied by $𝔼\Vert u\Vert^{4} \lt \infty$ and $𝔼\Vert Z\Vert^{4} \lt \infty$), $𝑸 _ {Z} := 𝔼[ZZ^{\prime}] \gt 0$, $\Sigma := 𝔼[uu^{\prime}] \gt 0$ (hence $\Sigma _ {22} \gt 0$), and $𝔼[u _ {2}u _ {2}^{\prime} \otimes ZZ^{\prime}] \gt 0$ (ensuring the limiting $\ell \times k$ Gaussian matrix $𝑸 _ {Z}𝑪 + \xi _ {2}$ has full column rank $k$ $ℙ$-a.s., and for LIML assume $𝔼[uu^{\prime} \otimes ZZ^{\prime}] \gt 0$ so the minimum generalized eigenvalue $\mu^{\ast}$ of the $(1 + k) \times (1 + k)$ continuous random pencil is a.s. simple with $\widehat{\gamma} _ {1}^{\ast} \neq 0$!). Complete verification of every step and the weak-IV bias toward OLS: (1) *OLS inconsistency*: Substituting $𝑿 = n^{-1/2}𝒁𝑪 + 𝑼 _ {2}$ gives $n^{-1}𝑿^{\prime}𝑿 = n^{-2}𝑪^{\prime}𝒁^{\prime}𝒁𝑪 + n^{-3/2}(𝑪^{\prime}𝒁^{\prime}𝑼 _ {2} + 𝑼 _ {2}^{\prime}𝒁𝑪) + n^{-1}𝑼 _ {2}^{\prime}𝑼 _ {2} = O _ {p}(n^{-1}) + O _ {p}(n^{-1}) + \Sigma _ {22} + o _ {p}(1) \xrightarrow{p} \Sigma _ {22} \gt 0$ and $n^{-1}𝑿^{\prime}𝒆 = n^{-3/2}𝑪^{\prime}𝒁^{\prime}𝒆 + n^{-1}𝑼 _ {2}^{\prime}𝒆 = O _ {p}(n^{-1}) + \Sigma _ {2e} + o _ {p}(1) \xrightarrow{p} \Sigma _ {2e}$. (2) *2SLS limit and bias toward OLS*: Since $\mathop{\mathrm{vec}}\nolimits(Z _ {i}u _ {i}^{\prime}) = (u _ {i} \otimes Z _ {i}) \in L^{2}(ℙ)$ with mean ${0}$ and covariance $𝔼[uu^{\prime} \otimes ZZ^{\prime}]$, `Theorem 6.3` gives $n^{-1/2}𝒁^{\prime}𝑼 \xrightarrow{d} \xi = [\xi _ {1}, \xi _ {2}]$. Because $\lbrace 𝑴 \in ℝ^{\ell \times k} : \mathop{\mathrm{rank}}\nolimits(𝑴) \lt k\rbrace$ is a proper real-algebraic variety of Lebesgue measure zero and $\mathop{\mathrm{vec}}\nolimits(𝑸 _ {Z}𝑪 + \xi _ {2})$ has a non-degenerate Gaussian density on $ℝ^{\ell k}$, $ℙ\big(\det((𝑸 _ {Z}𝑪 + \xi _ {2})^{\prime}𝑸 _ {Z}^{-1}(𝑸 _ {Z}𝑪 + \xi _ {2})) \gt 0\big) = 1$, so the inverse map is continuous off a null set of the limit and `Theorem 6.7` justifies (12.72)! Moreover, under conditional homoskedasticity $𝔼[uu^{\prime} \mid Z] = \Sigma$, $\xi _ {e} = \xi(1, -\beta^{\prime})^{\prime}$ decomposes orthogonally as $\xi _ {e} = \xi _ {2}\Sigma _ {22}^{-1}\Sigma _ {2e} + \xi _ {e \cdot 2}$ with $\xi _ {e \cdot 2} \perp \xi _ {2}$ (independent), so the conditional mean of the 2SLS weak-IV limit given $\xi _ {2}$ equals $(𝑾 _ {2}^{\prime}𝑾 _ {2})^{-1}𝑾 _ {2}^{\prime}𝑸 _ {Z}^{-1/2}\xi _ {2}\Sigma _ {22}^{-1}\Sigma _ {2e}$ where $𝑾 _ {2} := 𝑸 _ {Z}^{1/2}𝑪 + 𝑸 _ {Z}^{-1/2}\xi _ {2}$—which equals the exact OLS inconsistency $\Sigma _ {22}^{-1}\Sigma _ {2e}$ when $𝑪 = 0$ and has the ratio-of-expectations approximation $\ell(𝑪^{\prime}𝑸 _ {Z}𝑪 + \ell\Sigma _ {22})^{-1}\Sigma _ {2e}$ (equal to $\frac{\ell}{\mu^{2} + \ell}\Sigma _ {22}^{-1}\Sigma _ {2e}$ with $\mu^{2} := 𝑪^{\prime}𝑸 _ {Z}𝑪/\Sigma _ {22}$ when $k = 1$)! (3) *LIML limit*: Note $\bar{\beta} = [\beta, 𝑰 _ {k}] \in ℝ^{k \times (1 + k)}$ gives $\overrightarrow{𝒀} = [𝒀 _ {1}, 𝑿] = n^{-1/2}𝒁𝑪\bar{\beta} + 𝑼$, so $n^{-1}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} = n^{-1}𝑼^{\prime}𝑼 - n^{-1}(n^{-1/2}𝑼^{\prime}𝒁)(n^{-1}𝒁^{\prime}𝒁)^{-1}(n^{-1/2}𝒁^{\prime}𝑼) = \Sigma + o _ {p}(1) - O _ {p}(n^{-1}) \xrightarrow{p} \Sigma \gt 0$. Continuity of the minimum generalized eigenvalue (`Result (A.15 generalized extrema of quadratic forms)`; Horn and Johnson (2012, Corollary 6.3.8)) gives $n\widehat{\mu} \xrightarrow{d} \mu^{\ast}$, and a.s. strict interlacing $\mu^{\ast} \lt \min _ {v \neq 0}\frac{v^{\prime}𝑾 _ {2}^{\prime}𝑾 _ {2}v}{v^{\prime}\Sigma _ {22}v}$ under continuous non-degenerate $\xi$ ensures $(𝑸 _ {Z}𝑪 + \xi _ {2})^{\prime}𝑸 _ {Z}^{-1}(𝑸 _ {Z}𝑪 + \xi _ {2}) - \mu^{\ast}\Sigma _ {22} \gt 0$ $ℙ$-a.s. When included exogenous regressors $X _ {1} = Z _ {1}$ are present, all three limits hold verbatim after replacing $Z$ with $\widetilde{Z} _ {2} = Z _ {2} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}Z _ {1}$ via FWL.

**Note.** The derivations for OLS, 2SLS, and LIML (defining $𝑸 _ Z = \mathop{\mathrm{plim}}\nolimits n^{-1}𝒁'𝒁$, $\xi$, and $\xi _ e = \xi(1, -\beta')'$) precede the theorem box in Section 12.36. Section 12.36 Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 2763-2787; proof lines 2661-2761; manuscript p. 389.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/WeakIVLIML.lean#L157-L229)
