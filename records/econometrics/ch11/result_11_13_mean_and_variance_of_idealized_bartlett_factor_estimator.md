[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.13 mean and variance of idealized Bartlett factor estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 Bartlett scoring estimator)

**Regime.** Linear factor model X_i = Lambda F_i + u_i with known full-column-rank Lambda, invertible Psi = E[u_i u_i'], and E[u_i &#124; F_i] = 0 (or fixed F_i with E[u_i] = 0).

**Delivers.** Linear error representation F_hat_i = F_i + (Lambda' Psi^{-1} Lambda)^{-1} Lambda' Psi^{-1} u_i, unbiasedness, and covariance matrix (Lambda' Psi^{-1} Lambda)^{-1} of the idealized GLS factor estimator.

**Statement.**
The idealized version satisfies

$$
    \widehat{F} _ {i}=\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1}\left(\Lambda F _ {i}+u _ {i}\right)=F _ {i}+\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1} u _ {i}
$$

which is unbiased for $F _ {i}$ and has variance $\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1}$. Thus the Barlett scoring estimator is typically described as "unbiased" though this is actually a property of its idealized version $\widehat{F} _ {i}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (hypotheses and omitted proof): Assume $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r \le k$, $\Psi = 𝔼[u _ {i}u _ {i}^{\prime}] \gt 0$ (so $\Lambda^{\prime}\Psi^{-1}\Lambda \gt 0$ is nonsingular), and conditional mean-zero and homoskedastic idiosyncratic errors given $F _ {i}$, namely $𝔼[u _ {i} \mid F _ {i}] = 0$ and $𝔼[u _ {i}u _ {i}^{\prime} \mid F _ {i}] = \Psi$ (or treat $F _ {i} \in ℝ^{r}$ as deterministic with $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$). *Proof*: Substituting $X _ {i} = \Lambda F _ {i} + u _ {i}$ gives $\widehat{F} _ {i} - F _ {i} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}u _ {i}$. Conditioning on $F _ {i}$ yields $𝔼[\widehat{F} _ {i} \mid F _ {i}] = F _ {i} + (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}𝔼[u _ {i} \mid F _ {i}] = F _ {i}$ (exact conditional unbiasedness for the realized $F _ {i}$, whereas unconditional $𝔼[\widehat{F} _ {i}] = 0 = 𝔼[F _ {i}]$ holds trivially even for the zero estimator), and $\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}] = 𝔼[(\widehat{F} _ {i} - F _ {i})(\widehat{F} _ {i} - F _ {i})^{\prime} \mid F _ {i}] = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}\Psi\Psi^{-1}\Lambda(\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}$ (which also equals the unconditional MSE $𝔼[(\widehat{F} _ {i} - F _ {i})(\widehat{F} _ {i} - F _ {i})^{\prime}]$ under the weaker projection assumptions $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$, and achieves the Gauss–Markov minimum conditional variance among conditionally unbiased linear estimators $𝑪X _ {i}$ satisfying $𝑪\Lambda = 𝑰 _ {r}$ by `Theorem 4.5`).

**Note.** Unbiasedness and the variance formula follow directly from the linear error representation in the statement together with E[u_i] = 0 and E[u_i u_i'] = Psi. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 897-903; manuscript p. 323-324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1726-L1917)
