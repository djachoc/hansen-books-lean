[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.5 NLLS covariance matrix estimators)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.4 linearized regressor and asymptotic variance matrices), Definition (23.5 estimated linearized regressor)

**Statement.**
The covariance matrix components are estimated as

$$
    \begin{aligned}
    & \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{m} _ {\theta i} \widehat{m} _ {\theta i}^{\prime} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{m} _ {\theta i} \widehat{m} _ {\theta i}^{\prime} \widehat{e} _ {i}^{2} \cr
    & \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Omega} \widehat{𝑸}^{-1} \qquad (23.6)
    \end{aligned}
$$

where $\widehat{e} _ {i}=Y _ {i}-m\left(X _ {i}, \widehat{\theta}\right)$ are the NLLS residuals. Standard errors are calculated conventionally as the square roots of the diagonal elements of $n^{-1} \widehat{𝑽}$.

If the error is homoskedastic the covariance matrix can be estimated using the formula

$$
    \begin{aligned}
    & \widehat{𝑽}^{0}=\widehat{𝑸}^{-1} \widehat{\sigma}^{2} \cr
    & \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

If the observations satisfy cluster dependence then a standard cluster variance estimator can be used, again treating the linearized regressor estimate $\widehat{m} _ {\theta i}$ as the effective regressor.

**Note (addendum).** Mathematical completion: By outer-product construction, $\widehat{𝑸} \ge 0$ and $\widehat{\Omega} \ge 0$ are symmetric positive semidefinite; algebraic existence of $\widehat{𝑸}^{-1}$ in (23.6) requires $\mathop{\mathrm{rank}}\nolimits[\widehat{m} _ {\theta 1}, \dots, \widehat{m} _ {\theta n}] = k$ (hence $n \ge k$), which holds w.p.a. 1 whenever $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$, ensuring $\widehat{𝑽} \ge 0$ and $\widehat{𝑽}^{0} \ge 0$. Under `Assumption 23.1` and the local supremum-envelope form of `Assumption 23.2` on $\overline{B}(\theta _ {0}, r _ {0})$ with $\theta \mapsto m _ {\theta}(X, \theta)$ a.s. continuous on $\overline{B}(\theta _ {0}, r _ {0})$, we have $\Vert m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}\Vert \le M _ {1}(X)^{2} \in L^{2} \subset L^{1}$, $(Y - m(X, \theta))^{2} \le 2Y^{2} + 2M _ {0}(X)^{2} \in L^{2} \subset L^{1}$, and $\Vert m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}(Y - m(X, \theta))^{2}\Vert \le M _ {1}(X)^{2}(2Y^{2} + 2M _ {0}(X)^{2}) \in L^{1}$ by `Result (Cauchy-Schwarz Inequality B.32)`. Applying `Theorem 22.2` (or Newey and McFadden (1994, Lemma 4.3)) with $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ gives $\widehat{𝑸} \xrightarrow{p} 𝑸$, $\widehat{\Omega} \xrightarrow{p} \Omega$, and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$, so `Theorem 6.6` yields $\widehat{𝑽} \xrightarrow{p} 𝑽$ (and $\widehat{𝑽}^{0} \xrightarrow{p} \sigma^{2}𝑸^{-1}$ under $𝔼[e^{2} \mid X] = \sigma^{2}$). Two cautions apply: (1) under *misspecification* ($m(X, \theta _ {0}) \ne 𝔼[Y \mid X]$), $\widehat{𝑸}$ in (23.6) omits $-n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \widehat{\theta})\widehat{e} _ {i}$ and is inconsistent for $𝑸 _ {\text{mis}}$, requiring the full-Hessian sandwich estimator of `Definition (22.8 sandwich covariance matrix estimator)` (White (1982b)); (2) under cluster dependence across $G$ independent clusters ($n = \sum _ {g=1}^{G}n _ {g}$), replacing $\widehat{\Omega}$ by $\widehat{\Omega} _ {\text{cl}} = n^{-1}\sum _ {g=1}^{G}\bigl(\sum _ {j=1}^{n _ {g}}\widehat{m} _ {\theta, gj}\widehat{e} _ {gj}\bigr)\bigl(\sum _ {j=1}^{n _ {g}}\widehat{m} _ {\theta, gj}\widehat{e} _ {gj}\bigr)^{\prime} \ge 0$ is consistent as $G \to \infty$ when $(\max _ {1\le g\le G}n _ {g}^{2})/n \to 0$ (Hansen and Lee (2019)).

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 225-246; manuscript p. 778-779.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)
