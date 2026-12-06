[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.6 delta-method covariance matrix estimators)

**Depends on:** Definition (11.5 plug-in estimator of cross-equation parameter function), Definition (11.6 covariance matrix estimators for systems least squares)

**Statement.**
Covariance matrix estimators for $\widehat{\theta}$ are found as

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹} \cr
    \widehat{𝑽} _ {\widehat{\theta}}^{0} & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}}^{0} \widehat{𝑹} \cr
    \widehat{𝑹} & =\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $r$ is continuously differentiable on an open neighborhood $U \subseteq ℝ^{\bar{k}}$ of $\beta$ (with Borel-measurable extension outside $U$), $\widehat{𝑽} _ {\widehat{\theta}} \ge 0$ and $\widehat{𝑽} _ {\widehat{\theta}}^{0} \ge 0$ inherit symmetry and positive semidefiniteness from $\widehat{𝑽} _ {\widehat{\beta}}$ and $\widehat{𝑽} _ {\widehat{\beta}}^{0}$. Moreover, under `Theorem 11.2` and `Theorem 11.3`, $\widehat{\beta} \xrightarrow{p} \beta$ and continuity of $b \mapsto \frac{\partial}{\partial b}r(b)^{\prime}$ at $\beta$ imply $\widehat{𝑹} \xrightarrow{p} 𝑹$ by `Theorem 6.6`, so $n\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑹}^{\prime}(n\widehat{𝑽} _ {\widehat{\beta}})\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑽 _ {\beta}𝑹 = 𝑽 _ {\theta}$ and $n\widehat{𝑽} _ {\widehat{\theta}}^{0} \xrightarrow{p} 𝑹^{\prime}𝑽 _ {\beta}^{0}𝑹$ (with $n\widehat{𝑽} _ {\widehat{\theta}} \gt 0$ w.p.a. 1 whenever $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and ${\Omega \gt 0}$).

**Note.** Section 11.6 Covariance Matrix Estimation. Source passage: Ch_11/Ch_11.md, lines 410-418; manuscript p. 313.
