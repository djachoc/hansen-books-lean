[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.5 instrument for measurement error in the regressor)

**Depends on:** Definition 12.1, Example (12.3 measurement error in the regressor)

**Statement.**
**Measurement error in the regressor.** When $X$ is a mis-measured version of $Z$ a common choice for an instrument $Z _ {2}$ is an alternative measurement of $Z$. For this $Z _ {2}$ to satisfy the property of an instrumental variable the measurement error in $Z _ {2}$ must be independent of that in $X$.

**Note (addendum).** Mathematical completion: In the classical errors-in-variables setup $Y = Z^{\prime}\beta + e$ and $X = Z + u _ {1}$ (`Example (12.3 measurement error in the regressor)`), let $Z _ {2} = Z + u _ {2} \in ℝ^{k}$ be a second noisy measurement of the latent vector $Z$ with $𝔼\Vert Z\Vert^{2}, 𝔼\Vert u _ {1}\Vert^{2}, 𝔼\Vert u _ {2}\Vert^{2}, 𝔼[e^{2}] \lt \infty$. Writing the observed structural equation $Y = X^{\prime}\beta + v$ with $v = e - u _ {1}^{\prime}\beta$, `Definition 12.1` requires *only* uncorrelatedness rather than full statistical independence: if $𝔼[Z e] = 0$, $𝔼[u _ {2}e] = 0$, $𝔼[Zu _ {1}^{\prime}] = 0$, $𝔼[Zu _ {2}^{\prime}] = 0$, and $𝔼[u _ {2}u _ {1}^{\prime}] = 0$, then (12.5) holds via $𝔼[Z _ {2}v] = 𝔼[(Z + u _ {2})(e - u _ {1}^{\prime}\beta)] = -𝔼[u _ {2}u _ {1}^{\prime}]\beta = 0$, (12.6) holds via $𝔼[Z _ {2}Z _ {2}^{\prime}] = 𝔼[ZZ^{\prime}] + 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$ whenever $𝔼[ZZ^{\prime}] \gt 0$, and full-rank relevance (12.7) holds via $𝔼[Z _ {2}X^{\prime}] = 𝔼[(Z + u _ {2})(Z + u _ {1})^{\prime}] = 𝔼[ZZ^{\prime}] \gt 0$ (`rank = k`), consistently recovering $\beta = (𝔼[Z _ {2}X^{\prime}])^{-1}𝔼[Z _ {2}Y]$ without attenuation!

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 250-250; manuscript p. 337.
