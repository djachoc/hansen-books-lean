[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.7 asymptotic covariance simplification under correct specification)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices), Result (25.7 score square identity and logit variance formula), Theorem 25.3, Theorem 25.4

**Regime.** correctly specified logit or probit model; regularity conditions of Theorem 25.3 or Theorem 25.4

**Delivers.** information matrix equality simplifications V_logit = Q_logit^{-1}, V_probit = Q_probit^{-1}, and Omega_probit = Q_probit = E[X X' lambda(X'beta^probit) lambda(-X'beta^probit)]

**Statement.**
Under correct specification the information matrix equality implies the simplifications $𝑽 _ {\text {logit }}=𝑸 _ {\text {logit }}^{-1}$ and $𝑽 _ {\text {probit }}=𝑸 _ {\text {probit }}^{-1}$. We also have the simplification

$$
    \Omega _ {\text {probit }}=𝑸 _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(X^{\prime} \beta^{\text {probit }}\right) \lambda\left(-X^{\prime} \beta^{\text {probit }}\right)\right] . \qquad (25.15)
$$

**Referenced equations:**

$$
    \Omega _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)^{2}\right] . \qquad (25.13)
$$

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

**Proof.**
This follows from (25.14), which for the probit model can be written as

$$
    \lambda\left(Z^{\prime} \beta\right)^{2}=\lambda\left(X^{\prime} \beta\right) \lambda\left(-X^{\prime} \beta\right) \frac{\left(Y-\Phi\left(X^{\prime} \beta\right)\right)^{2}}{\Phi\left(X^{\prime} \beta\right)\left(1-\Phi\left(X^{\prime} \beta\right)\right)} .
$$

Under correct specification $𝔼[Y \mid X]=\Phi\left(X^{\prime} \beta\right)$ and $𝔼\left[\left(Y-\Phi\left(X^{\prime} \beta\right)\right)^{2} \mid X\right]=\Phi\left(X^{\prime} \beta\right)\left(1-\Phi\left(X^{\prime} \beta\right)\right)$. Taking expectations given $X$ the above expression simplifies to $\lambda\left(X^{\prime} \beta\right) \lambda\left(-X^{\prime} \beta\right)$. Inserted into (25.13) yields (25.15).

**Note (addendum).** Mathematical completion: Under correct specification $ℙ[Y = 1 \mid X] = G(X^{\prime}\beta _ {0})$ a.s. for any $C^{2}$ symmetric link $G : ℝ \to (0, 1)$ ($G(-u) = 1 - G(u)$, $g = G^{\prime}$ even, $g^{\prime}$ odd via $g^{\prime}(-u) = -g^{\prime}(u){}$) with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 \gt 0$, we can prove $\Omega = 𝑸$ directly without invoking unverified smoothness hypotheses of `hansen_2022_probabilitystatistics :: Theorem 10.5`: first, taking $𝔼[\cdot \mid X]$ in (25.14) and using $𝔼[(Y - G(X^{\prime}\beta _ {0}))^{2} \mid X] = G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))$ a.s. (`Result (25.2 regression representation of binary choice)`) cancels one factor of $G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))$ in the denominator, giving $\Omega = 𝔼\bigl[\frac{g(X^{\prime}\beta _ {0})^{2}}{G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))}XX^{\prime}\bigr]$; second, setting $u = X^{\prime}\beta _ {0}$ and using $H(t) = (g(t)^{2} - G(t)g^{\prime}(t))/G(t)^{2}$ gives $𝔼[H(Z^{\prime}\beta _ {0}) \mid X] = G(u)H(u) + G(-u)H(-u) = \bigl(\frac{g(u)^{2}}{G(u)} - g^{\prime}(u)\bigr) + \bigl(\frac{g(u)^{2}}{1 - G(u)} - g^{\prime}(-u)\bigr) = \frac{g(u)^{2}}{G(u)(1 - G(u))}$ since $-g^{\prime}(-u) = +g^{\prime}(u)$ cancels $-g^{\prime}(u)$, proving $𝑸 = \Omega \gt 0$ and $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1} = 𝑸^{-1}$ (for probit, $\phi(u)^{2}/(\Phi(u)\Phi(-u)) = \lambda(u)\lambda(-u)$ yields (25.15), requiring only $𝔼\Vert X\Vert^{2} \lt \infty$). Under misspecification ($P(X) \ne G(X^{\prime}\beta _ {0}){}$), $\Omega \ne 𝑸$ so the QMLE sandwich variance $𝑸^{-1}\Omega 𝑸^{-1}$ (Gourieroux, Monfort, and Trognon (1984)) is mandatory; moreover, unlike OLS, latent conditional heteroskedasticity $Y^{\ast} = X^{\prime}\beta _ {0} + e$ with $e \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ makes homoskedastic probit/logit inconsistent for $\beta _ {0}$ even up to scale—for example, if $Y^{\ast} = 1 + X + e$ with $X \in \lbrace0, 1\rbrace$, $ℙ[X = 1] = 1/2$, $\sigma(0) = 1$, and $\sigma(1) = 4$, then $P(0) = \Phi(1)$ and $P(1) = \Phi(1/2)$, so $\beta _ {1}^{\mathrm{probit}} = -1/2 \lt 0$ reverses the sign of the true slope $+1$.

**Note.** The derivation of (25.15) from (25.14) and conditional moments of $Y$ given $X$ immediately follows display (25.15). Through Theorem 25.3, the asymptotic covariance matrix $𝑽 _ {\text{logit}}$ sits downstream of Exercise 25.5 (marked UNVERIFIED). Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 382-386; proof lines 388-394; manuscript p. 819.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1275-L1347)
