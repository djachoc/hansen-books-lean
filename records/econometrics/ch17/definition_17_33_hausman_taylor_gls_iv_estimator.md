[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.33 Hausman-Taylor GLS-IV estimator)

**Depends on:** Definition (17.15 feasible random effects GLS estimator), Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Statement.**
Hausman and Taylor derived their estimator under the stronger assumption that the errors $\varepsilon _ {i t}$ and $u _ {i}$ are strictly mean independent and homoskedastic and consequently proposed a GLS-type estimator which is more efficient when these assumptions are correct. Define $\Omega=\mathop{\mathrm{diag}}\nolimits\left(\Omega _ {i}\right)$ where $\Omega _ {i}=𝑰 _ {i}+$ $𝟏 _ {i} 𝟏 _ {i}^{\prime} \sigma _ {u}^{2} / \sigma _ {\varepsilon}^{2}$ and $\sigma _ {\varepsilon}^{2}$ and $\sigma _ {u}^{2}$ are the variances of the error components $\varepsilon _ {i t}$ and $u _ {i}$. Define as well the transformed variables $\widetilde{𝒀}=\Omega^{-1 / 2} 𝒀, \widetilde{𝑿}=\Omega^{-1 / 2} 𝑿$ and $\widetilde{𝒁}=\Omega^{-1 / 2} 𝒁$. The Hausman-Taylor estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{ht}} & =\left(𝑿^{\prime} \Omega^{-1} 𝒁\left(𝒁^{\prime} \Omega^{-1} 𝒁\right)^{-1} 𝒁^{\prime} \Omega^{-1} 𝑿\right)^{-1}\left(𝑿^{\prime} \Omega^{-1} 𝒁\left(𝒁^{\prime} \Omega^{-1} 𝒁\right)^{-1} 𝒁^{\prime} \Omega^{-1} 𝒀\right) \cr
    & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝒁}\left(\widetilde{𝒁}^{\prime} \widetilde{𝒁}\right)^{-1} \widetilde{𝒁}^{\prime} \widetilde{𝑿}\right)^{-1}\left(\widetilde{𝑿}^{\prime} \widetilde{𝒁}\left(\widetilde{𝒁}^{\prime} \widetilde{𝒁}\right)^{-1} \widetilde{𝒁}^{\prime} \widetilde{𝒀}\right) .
    \end{aligned}
$$

Recall from (17.47) that $\Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}$ where $\rho _ {i}$ is defined in (17.46). Thus

$$
    \begin{aligned}
    \widetilde{Y} _ {i} & =Y _ {i}-\left(1-\rho _ {i}\right) \bar{Y} _ {i} \cr
    \widetilde{X} _ {1 i} & =X _ {1 i}-\left(1-\rho _ {i}\right) \bar{X} _ {1 i} \cr
    \widetilde{X} _ {2 i} & =X _ {2 i}-\left(1-\rho _ {i}\right) \bar{X} _ {2 i} \cr
    \widetilde{Z} _ {1 i} & =\rho _ {i} Z _ {1 i} \cr
    \widetilde{Z} _ {2 i} & =\rho _ {i} Z _ {2 i} \cr
    \widetilde{\dot{X}} _ {1 i} & =\dot{X} _ {1 i} \cr
    \widetilde{\dot{X}} _ {2 i} & =\dot{X} _ {2 i} .
    \end{aligned}
$$

It follows that the Hausman-Taylor estimator can be calculated by 2SLS regression of $\widetilde{𝒀} _ {i}$ on $\left(\widetilde{𝑿} _ {1 i}, \widetilde{𝑿} _ {2 i}, \rho _ {i} 𝒁 _ {1 i}, \rho _ {i} 𝒁 _ {2 i}\right)$ using the instruments $\left(\dot{𝑿} _ {1 i}, \dot{𝑿} _ {2 i}, \rho _ {i} \overline{𝑿} _ {1 i}, \rho _ {i} 𝒁 _ {2 i}\right)$.

When the panel is balanced the coefficients $\rho _ {i}$ all equal and scale out from the instruments. Thus the estimator can be calculated by 2SLS regression of $\widetilde{𝒀} _ {i}$ on ( $\widetilde{𝑿} _ {1 i}, \widetilde{𝑿} _ {2 i}, 𝒁 _ {1 i}, 𝒁 _ {2 i}$ ) using the instruments $\left(\dot{𝑿} _ {1 i}, \dot{𝑿} _ {2 i}, \overline{𝑿} _ {1 i}, 𝒁 _ {2 i}\right)$.

In practice $\rho _ {i}$ is unknown. It can be estimated as in (17.48) with the modification that the error variance is estimated from the untransformed 2SLS regression. Under the homoskedasticity assumptions used by Hausman and Taylor the estimator $\widehat{\beta} _ {\mathrm{ht}}$ has a classical asymptotic covariance matrix. When these assumptions are relaxed the covariance matrix can be estimated using cluster-robust methods.

**Referenced equations:**

$$
    \rho _ {i}=\frac{\sigma _ {\varepsilon}}{\sqrt{\sigma _ {\varepsilon}^{2}+T _ {i} \sigma _ {u}^{2}}} . \qquad (17.46)
$$

$$
    \Omega _ {i}^{-1 / 2}=𝑴 _ {i}+\rho _ {i} 𝑷 _ {i}=𝑰 _ {i}-\left(1-\rho _ {i}\right) 𝑷 _ {i} . \qquad (17.47)
$$

$$
    \widehat{\rho} _ {i}=\frac{\widehat{\sigma} _ {\varepsilon}}{\sqrt{\widehat{\sigma} _ {\varepsilon}^{2}+T _ {i} \widehat{\sigma} _ {u}^{2}}} \qquad (17.48)
$$

**Note (printed slip).** In both the unbalanced-panel and balanced-panel 2SLS descriptions of the Hausman-Taylor estimator, the instrument list prints endogenous $\rho _ {i} 𝒁 _ {2 i}$ and $𝒁 _ {2 i}$ instead of exogenous $\rho _ {i} 𝒁 _ {1 i}$ and $𝒁 _ {1 i}$.

**Note (addendum).** Mathematical completion: (1) *Why untransformed instruments equal transformed instruments*: Reading exogenous $\rho _ {i}𝒁 _ {1i}$ and $𝒁 _ {1i}$ in place of printed $\rho _ {i}𝒁 _ {2i}$ and $𝒁 _ {2i}$ in the instrument lists, observe that applying $\boldsymbol{\Omega} _ {i}^{-1/2} = 𝑴 _ {i} + \rho _ {i}𝑷 _ {i}$ ((17.47)) to the raw HT instrument matrix $𝒁 _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}, \overline{𝑿} _ {1i}, 𝒁 _ {1i}]$ yields $\widetilde{𝒁} _ {i} = \boldsymbol{\Omega} _ {i}^{-1/2}𝒁 _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}, \rho _ {i}\overline{𝑿} _ {1i}, \rho _ {i}𝒁 _ {1i}]$ (because $𝑴 _ {i}\dot{𝑿} _ {ji} = \dot{𝑿} _ {ji}$, $𝑷 _ {i}\dot{𝑿} _ {ji} = 𝟎$, and $𝑴 _ {i}\overline{𝑿} _ {1i} = 𝟎, 𝑷 _ {i}\overline{𝑿} _ {1i} = \overline{𝑿} _ {1i}$!). Moreover, on a *balanced* panel ($\rho _ {i} \equiv \rho \gt 0$), $\widetilde{𝒁} = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]\mathop{\mathrm{diag}}\nolimits(𝑰 _ {k _ {1}+k _ {2}}, \rho 𝑰 _ {k _ {1}+\ell _ {1}})$ has the **exact same column space** as untransformed $𝒁 = [\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]$, so $𝑷 _ {\widetilde{𝒁}} = 𝑷 _ {𝒁}$ and balanced-panel $\widehat{\beta} _ {\mathrm{ht}}$ can be computed by instrumenting $(\widetilde{𝒀}, \widetilde{𝑿})$ with untransformed $𝒁$! (2) *Consistent variance-component estimation and efficiency*: In feasible HT (`xthtaylor` in Stata; Hausman and Taylor (1981, Section 2.4); Baltagi (2013, Section 7.4)), $\widehat{\sigma} _ {\varepsilon}^{2} = (n - N)^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it,\mathrm{fe}}^{2}$ is estimated from the within regression of $\dot{Y} _ {it}$ on $(\dot{X} _ {1it}, \dot{X} _ {2it})$, while consistent estimation of $\sigma _ {u}^{2}$ uses the second-step IV/2SLS residuals $\widehat{\eta} _ {i} := \bar{Y} _ {i} - \bar{X} _ {1i}^{\prime}\widehat{\beta} _ {1,\mathrm{fe}} - \bar{X} _ {2i}^{\prime}\widehat{\beta} _ {2,\mathrm{fe}} - Z _ {1i}^{\prime}\widehat{\gamma} _ {1,\mathrm{iv}} - Z _ {2i}^{\prime}\widehat{\gamma} _ {2,\mathrm{iv}}$ via $\widehat{\sigma} _ {u}^{2} = \max(0, N^{-1}\sum _ {i=1}^{N}\widehat{\eta} _ {i}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/\bar{T})$ (since $\eta _ {i} = u _ {i} + \bar{\varepsilon} _ {i}$ has $\mathop{\mathrm{var}}\nolimits(\eta _ {i}) = \sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i}$). Under conditional homoskedasticity $\mathop{\mathrm{var}}\nolimits(𝒆 _ {i} \mid 𝑿 _ {1i}, 𝑿 _ {2i}, Z _ {1i}, Z _ {2i}) = \sigma _ {\varepsilon}^{2}\boldsymbol{\Omega} _ {i}$ with $k _ {1} \ge \ell _ {2}$, $\widehat{\beta} _ {\mathrm{ht}}$ achieves the optimal instrumental-variable covariance $\sigma _ {\varepsilon}^{2}(𝔼[\widetilde{𝑿} _ {i}^{\prime}\widetilde{𝒁} _ {i}] (𝔼[\widetilde{𝒁} _ {i}^{\prime}\widetilde{𝒁} _ {i}])^{-1}𝔼[\widetilde{𝒁} _ {i}^{\prime}\widetilde{𝑿} _ {i}])^{-1}$ and is strictly more efficient than fixed effects on $\beta _ {1}$ whenever $k _ {1} \gt \ell _ {2}$ (whereas if $k _ {1} = \ell _ {2}$ is just-identified on a balanced panel, $\widehat{\beta} _ {1,\mathrm{ht}} \equiv \widehat{\beta} _ {1,\mathrm{fe}}$ and $\widehat{\beta} _ {2,\mathrm{ht}} \equiv \widehat{\beta} _ {2,\mathrm{fe}}$ identically!; Amemiya and MaCurdy (1986) obtain further overidentifying efficiency gains by using each period $(X _ {1i1}, \dots, X _ {1iT})$ separately rather than only $\bar{X} _ {1i}$).

**Note.** Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1705-1732; manuscript p. 637.

**Note (references).** (1) Amemiya, Takeshi and Thomas E. MaCurdy (1986): “Instrumental-variable estimation of an error-components model,” *Econometrica*, 54, 869-880. · [DOI 10.2307/1912840](https://doi.org/10.2307/1912840) (2) Baltagi, Badi H. (2013): *Econometric Analysis of Panel Data*, Fifth Edition, Wiley. · [ISBN 978-1-118-67232-7](https://openlibrary.org/isbn/9781118672327) (3) Hausman, Jerry A. and William E. Taylor (1981): “Panel data and unobservable individual effects,” *Econometrica*, 49, 1377-1398. · [DOI 10.2307/1911406](https://doi.org/10.2307/1911406)
