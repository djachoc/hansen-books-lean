[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.8 logit and probit covariance matrix estimators)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices)

**Statement.**
For the logit model define $\widehat{\Lambda} _ {i}=\Lambda\left(X _ {i}^{\prime} \widehat{\beta}^{\text {logit }}\right)$ and

$$
    \begin{aligned}
    & \widehat{𝑸} _ {\text {logit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\Lambda} _ {i}\left(1-\widehat{\Lambda} _ {i}\right) \cr
    & \widehat{\Omega} _ {\text {logit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(Y _ {i}-\widehat{\Lambda} _ {i}\right)^{2} .
    \end{aligned}
$$

The sandwich covariance matrix estimator for $𝑽 _ {\text {logit }}$ is $\widehat{𝑽} _ {\text {logit }}=\widehat{𝑸} _ {\text {logit }}^{-1} \widehat{\Omega} _ {\text {logit }} \widehat{𝑸} _ {\text {logit }}^{-1}$. Under the assumption of correct specification we may alternatively use $\widehat{𝑽} _ {\text {logit }}^{0}=\widehat{𝑸} _ {\text {logit }}^{-1}$.

For the probit model define $\widehat{\mu} _ {i}=Z _ {i}^{\prime} \widehat{\beta}^{\text {probit }}, \widehat{\lambda} _ {i}=\lambda\left(\widehat{\mu} _ {i}\right)$, and

$$
    \begin{aligned}
    & \widehat{𝑸} _ {\text {probit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\lambda} _ {i}\left(\widehat{\mu} _ {i}+\widehat{\lambda} _ {i}\right) \cr
    & \widehat{\Omega} _ {\text {probit }}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\lambda} _ {i}^{2} .
    \end{aligned}
$$

The sandwich covariance matrix estimator for $𝑽 _ {\text {probit }}$ is $\widehat{𝑽} _ {\text {probit }}=\widehat{𝑸} _ {\text {probit }}^{-1} \widehat{\Omega} _ {\text {probit }} \widehat{𝑸} _ {\text {probit }}^{-1}$. Under the assumption of correct specification we may alternatively use

$$
    \widehat{𝑸} _ {\text {probit }}^{0}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \lambda\left(X^{\prime} \widehat{\beta}^{\text {probit }}\right) \lambda\left(-X^{\prime} \widehat{\beta}^{\text {probit }}\right)
$$

and $\widehat{𝑽} _ {\text {probit }}^{0}=\left(\widehat{𝑸}^{0}\right)^{-1}$.

**Note (printed slip).** In the display defining $\widehat{𝑸} _ {\text{probit}}^{0}$, the summand prints $\lambda(X'\widehat{\beta}^{\text{probit}})\lambda(-X'\widehat{\beta}^{\text{probit}})$ without the observation subscript $i$ on $X$; read $\lambda(X _ i'\widehat{\beta}^{\text{probit}})\lambda(-X _ i'\widehat{\beta}^{\text{probit}})$, and in $\widehat{𝑽} _ {\text{probit}}^{0} = (\widehat{𝑸}^{0})^{-1}$ read $(\widehat{𝑸} _ {\text{probit}}^{0})^{-1}$.

**Note (addendum).** Mathematical completion: For any finite $\widehat{\beta} \in ℝ^{k}$, strict positivity of $\widehat{\Lambda} _ {i}(1 - \widehat{\Lambda} _ {i})$, $\widehat{\lambda} _ {i}(\widehat{\mu} _ {i} + \widehat{\lambda} _ {i}) = H _ {\mathrm{probit}}(\widehat{\mu} _ {i})$, and $\lambda(X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}})\lambda(-X _ {i}^{\prime}\widehat{\beta}^{\mathrm{probit}})$ implies that $\widehat{𝑸} _ {\mathrm{logit}}$, $\widehat{𝑸} _ {\mathrm{probit}}$, and $\widehat{𝑸} _ {\mathrm{probit}}^{0}$ are symmetric positive definite (hence invertible) if and only if $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), while $\widehat{\Omega} _ {\mathrm{logit}}, \widehat{\Omega} _ {\mathrm{probit}} \ge 0$ ensure $\widehat{𝑽} _ {\mathrm{logit}}, \widehat{𝑽} _ {\mathrm{probit}} \ge 0$ and $\widehat{𝑽} _ {\mathrm{logit}}^{0}, \widehat{𝑽} _ {\mathrm{probit}}^{0} \gt 0$. Under `Theorem 25.3` (resp. `Theorem 25.4`), on any compact ball $\overline{B}(\beta _ {0}, r)$ the summands of $\widehat{𝑸}$ and $\widehat{\Omega}$ are a.s. continuous in $\beta$ with $L^{1}$ envelopes $\frac{1}{4}\Vert X _ {i}\Vert^{2}$ and $\Vert X _ {i}\Vert^{2}$ for logit (resp. $\Vert X _ {i}\Vert^{2}$ and $2\Vert X _ {i}\Vert^{2} + 2(\Vert\beta _ {0}\Vert + r)^{2}\Vert X _ {i}\Vert^{4}$ for probit), so `Theorem 22.2` (ULLN) and `Theorem 6.6` yield $\widehat{𝑽} _ {\mathrm{logit}} \xrightarrow{p} 𝑽 _ {\mathrm{logit}}$ and $\widehat{𝑽} _ {\mathrm{probit}} \xrightarrow{p} 𝑽 _ {\mathrm{probit}}$ under arbitrary misspecification. By contrast, under misspecification $\widehat{𝑽} _ {\mathrm{logit}}^{0} \xrightarrow{p} 𝑸 _ {\mathrm{logit}}^{-1} \ne 𝑽 _ {\mathrm{logit}}$, and $\widehat{𝑸} _ {\mathrm{probit}}^{0}$ does not even converge to $𝑸 _ {\mathrm{probit}}$ because $𝔼[H _ {\mathrm{probit}}(Z^{\prime}\beta^{\mathrm{probit}}) \mid X] \ne \lambda(X^{\prime}\beta^{\mathrm{probit}})\lambda(-X^{\prime}\beta^{\mathrm{probit}})$ when $P(X) \ne \Phi(X^{\prime}\beta^{\mathrm{probit}})$.

**Note.** Section 25.8 Covariance Matrix Estimation. Source passage: Ch_25/Ch_25.md, lines 398-424; manuscript p. 820.
