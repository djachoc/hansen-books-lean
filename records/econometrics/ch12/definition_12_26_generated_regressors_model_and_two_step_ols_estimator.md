[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.26 generated regressors model and two-step OLS estimator)

**Depends on:** none

**Statement.**
The "two-stage" form of the 2SLS estimator is an example of what is called "estimation with generated regressors". We say a regressor is a **generated** if it is an estimate of an idealized regressor or if it is a function of estimated parameters. Typically, a generated regressor $\widehat{W}$ is an estimate of an unobserved ideal regressor $W$. As an estimate, $\widehat{W} _ {i}$ is a function of the full sample not just observation $i$. Hence it is not "i.i.d." as it is dependent across observations which invalidates the conventional regression assumptions. Consequently, the sampling distribution of regression estimates is affected. Unless this is incorporated into our inference methods, covariance matrix estimates and standard errors will be incorrect.

The econometric theory of generated regressors was developed by Pagan (1984) for linear models and extended to nonlinear models and more general two-step estimators by Pagan (1986). Independently, similar results were obtained by Murphy and Topel (1985). Here we focus on the linear model:

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

The observables are $(Y, Z)$. We also have an estimate $\widehat{𝑨}$ of $𝑨$.

Given $\widehat{𝑨}$ we construct the estimate $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ of $W _ {i}$, replace $W _ {i}$ in (12.48) with $\widehat{W} _ {i}$, and then estimate $\beta$ by least squares, resulting in the estimator

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right) . \qquad (12.49)
$$

The regressors $\widehat{W} _ {i}$ are called **generated regressors**. The properties of $\widehat{\beta}$ are different than least squares with i.i.d. observations because the generated regressors are themselves estimates.

**Note (addendum).** Mathematical completion: In the linear generated-regressor model (12.48) ($Y = W^{\prime}\beta + v$, $W = 𝑨^{\prime}Z \in ℝ^{k}$, $𝔼[Z v] = 0$ with $Z \in ℝ^{\ell}$ and $𝑨 \in ℝ^{\ell \times k}$), assuming $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$, note that $𝔼[Wv] = 𝑨^{\prime}𝔼[Zv] = 0$ automatically, and $\beta$ is uniquely identified from $𝔼[Z(Y - Z^{\prime}𝑨\beta)] = 0$ (when $𝑨$ is identified) if and only if $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, which requires $\ell \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$ when $𝔼[ZZ^{\prime}] \gt 0$. In finite samples, the two-step OLS estimator $\widehat{\beta}$ in (12.49) exists and is unique if and only if $\sum _ {i=1}^{n}\widehat{W} _ {i}\widehat{W} _ {i}^{\prime} = \widehat{𝑨}^{\prime}(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime})\widehat{𝑨} \gt 0$ (requiring $\mathop{\mathrm{rank}}\nolimits(𝒁\widehat{𝑨}) = k$). Because $\widehat{W} _ {i} = \widehat{𝑨}^{\prime}Z _ {i}$ depends on the full sample through $\widehat{𝑨}$, when $\sqrt{n}(\widehat{𝑨} - 𝑨) = O _ {p}(1)$ the centered expansion $\sqrt{n}(\widehat{\beta} - \beta) = (\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨})^{-1}\big[\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\sqrt{n}(𝑨 - \widehat{𝑨})\beta + \widehat{𝑨}^{\prime}(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}v _ {i})\big]$ from (12.50) contains an $O _ {p}(1)$ first-stage estimation term $\sqrt{n}(𝑨 - \widehat{𝑨})\beta$ whenever ${\beta \neq 0}$, which is an instance of general two-step M/GMM plug-in asymptotics (Pagan (1984, Theorem 3); Murphy and Topel (1985, Theorem 1); Newey and McFadden (1994, Theorem 6.1)).

**Note.** Defines generated regressors $\widehat{W} _ i = \widehat{𝑨}'Z _ i$ in the linear model (12.48) and the two-step OLS estimator $\widehat{\beta}$ in (12.49). Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1557-1577; manuscript p. 364.

**Note (references).** (1) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877) (4) Pagan, Adrian (1986): “Two stage and related estimators and their applications,” *Review of Economic Studies*, 53, 517-538. · [DOI 10.2307/2297604](https://doi.org/10.2307/2297604)
