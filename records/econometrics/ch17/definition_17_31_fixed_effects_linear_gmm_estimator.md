[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.31 fixed effects linear GMM estimator)

**Depends on:** Assumption 17.4, Definition (17.28 fixed effects 2SLS model and estimator)

**Statement.**
Consider the just-identified 2SLS estimator. It solves the equation $\dot{𝒁}^{\prime}(\dot{𝒀}-\dot{𝑿} \beta)=0$. These are sample analogs of the population moment condition $𝔼\left[\dot{𝒁} _ {i}^{\prime}\left(\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \beta\right)\right]=0$. These population conditions hold at the true $\beta$ because $\dot{𝒁}^{\prime} u=𝒁^{\prime} 𝑴 𝑫 u=0$ as $u$ lies in the null space of $𝑫$, and $𝔼\left[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon}\right]=0$ is implied by Assumption 17.4.3.

The population orthogonality conditions hold in the overidentified case as well. In this case an alternative to 2SLS is GMM. Let $\widehat{𝑾}$ be an estimator of $𝑾=𝔼\left[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝒁} _ {i}\right]$, for example

$$
    \widehat{𝑾}=\frac{1}{N} \sum _ {i=1}^{N} \dot{𝒁} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \dot{𝒁} _ {i} \qquad (17.72)
$$

where $\widehat{\boldsymbol{\varepsilon}} _ {i}$ are the 2SLS fixed effects residuals. The GMM fixed effects estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(\dot{𝑿}^{\prime} \dot{𝒁} \widehat{𝑾}^{-1} \dot{𝒁}^{\prime} \dot{𝑿}\right)^{-1}\left(\dot{𝑿}^{\prime} \dot{𝒁} \widehat{𝑾}^{-1} \dot{𝒁}^{\prime} \dot{𝒀}\right) . \qquad (17.73)
$$

**Note (printed slip).** The opening paragraph prints $\text{'}\dot{𝒁}^{\prime} u = 𝒁^{\prime} 𝑴 𝑫 u = 0$ as $u$ lies in the null space of $𝑫$, and $𝔼[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon}] = 0$'; read $\dot{𝒁}^{\prime} 𝑫 u = 𝒁^{\prime} 𝑴 _ {𝑫} 𝑫 u = 0$ (since $𝑫 u$ lies in the null space of $𝑴 _ {𝑫}$) and $𝔼[\dot{𝒁} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}] = 0$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (17.72)–(17.73) requires $\widehat{𝑾} \gt 𝟎$ (hence $N \ge \ell$ since $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) \le \min(\ell, N)$, plus preliminary existence of $\widehat{\beta} _ {2\mathrm{sls}}$, i.e. $\dot{𝒁}^{\prime}\dot{𝒁} \gt 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$) and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$ (making $\dot{𝑿}^{\prime}\dot{𝒁}\widehat{𝑾}^{-1}\dot{𝒁}^{\prime}\dot{𝑿} \gt 𝟎$). Under `Assumption 17.4` plus strict positive definiteness $𝑾 = \boldsymbol{\Omega} _ {Z\varepsilon} = 𝔼[\dot{𝒁} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime}\dot{𝒁} _ {i}] \gt 𝟎$ (an essential extra hypothesis beyond `Assumption 17.4`! For instance, if an instrument vector contains two variables whose within deviations are collinear on the support of $\boldsymbol{\varepsilon} _ {i} \ne 𝟎$, $𝑾$ is singular even when $𝑸 _ {ZZ} \gt 𝟎$), consistency $\widehat{𝑾} \xrightarrow{p} 𝑾$ (`Definition (17.30 cluster-robust covariance estimator for fixed effects 2SLS)`) and `Theorem 13.4` yield $\sqrt{N}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, (𝑸 _ {ZX}^{\prime}𝑾^{-1}𝑸 _ {ZX})^{-1})$, achieving the semiparametric linear-moment efficiency bound $(𝑸 _ {ZX}^{\prime}𝑾^{-1}𝑸 _ {ZX})^{-1} \le 𝑽 _ {\beta}^{2\mathrm{sls}}$ (Section 13.8) and admitting Hansen's overidentifying restrictions test $J = N(\frac{1}{N}\sum _ {i=1}^{N}\widehat{\boldsymbol{\varepsilon}} _ {i,\mathrm{gmm}}^{\prime}\dot{𝒁} _ {i})\widehat{𝑾}^{-1}(\frac{1}{N}\sum _ {i=1}^{N}\dot{𝒁} _ {i}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i,\mathrm{gmm}}) \xrightarrow{d} \chi _ {\ell - k}^{2}$ when $\ell \gt k$ (`Theorem 13.14`).

**Note.** Section 17.31 Linear GMM. Source passage: Ch_17/Ch_17.md, lines 1549-1561; manuscript p. 634.
