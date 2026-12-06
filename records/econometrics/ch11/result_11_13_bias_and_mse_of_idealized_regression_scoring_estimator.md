[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.13 bias and MSE of idealized regression scoring estimator)

**Depends on:** Definition (11.13 Bartlett scoring estimator), Result (11.13 mean and variance of idealized Bartlett factor estimator), Definition (11.13 regression scoring estimator)

**Regime.** Random factor model X_i = Lambda F_i + u_i with E[F_i] = 0, E[F_i F_i'] = I_r, E[u_i] = 0, E[F_i u_i'] = 0, and Sigma = Lambda Lambda' + Psi > 0.

**Delivers.** Conditional expectation Lambda' Sigma^{-1} Lambda F_i (shrinkage bias given F_i), unconditional MSE matrix, and positive definite MSE dominance over the idealized Bartlett estimator.

**Statement.**
The idealized version $F _ {i}^{\ast}$ has conditional expectation $\Lambda^{\prime} \Sigma^{-1} \Lambda F _ {i}$ and is thus biased for $F _ {i}$. Hence the regression scoring estimator $\bar{F} _ {i}$ is often described as "biased". Some algebraic manipulations reveal that $F _ {i}^{\ast}$ has MSE $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda^{\prime} \Lambda+\Psi\right)^{-1} \Lambda$ which is smaller (in a positive definite sense) than the MSE of the idealized Bartlett estimator $\widehat{F} _ {i}$.

**Proof.** Not proved in source.

**Note (printed slip).** The MSE of $F _ {i}^{\ast}$ is printed as $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda^{\prime}\Lambda+\Psi\right)^{-1}\Lambda$, where $\Lambda^{\prime}\Lambda$ ($r\times r$) and $\Psi$ ($k\times k$) are non-conformable; read $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda\Lambda^{\prime}+\Psi\right)^{-1}\Lambda=𝑰 _ {r}-\Lambda^{\prime}\Sigma^{-1}\Lambda$.

**Note (addendum).** Mathematical completion (omitted proof of conditional bias, MSE, and strict Loewner dominance): Assume $𝔼[F _ {i}] = 0$, $𝔼[F _ {i}F _ {i}^{\prime}] = 𝑰 _ {r}$, $𝔼[u _ {i}] = 0$, $𝔼[u _ {i} \mid F _ {i}] = 0$ (used for the conditional expectation claim; unconditional MSE requires only $𝔼[F _ {i}u _ {i}^{\prime}] = 0$), $\Psi = 𝔼[u _ {i}u _ {i}^{\prime}] \gt 0$ (so $\Sigma = \Lambda\Lambda^{\prime} + \Psi \gt 0$), and $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ (so $𝑴 := \Lambda^{\prime}\Psi^{-1}\Lambda \gt 0$ and the idealized Bartlett estimator $\widehat{F} _ {i}$ is defined). *Proof*: (1) *Conditional bias*: Given $F _ {i}$, $𝔼[F _ {i}^{\ast} \mid F _ {i}] = \Lambda^{\prime}\Sigma^{-1}(\Lambda F _ {i} + 𝔼[u _ {i} \mid F _ {i}]) = \Lambda^{\prime}\Sigma^{-1}\Lambda F _ {i}$, which equals $F _ {i}$ only at $F _ {i} = 0$ because, by the Woodbury identity (`Result (A.6 Woodbury matrix identity)`), $\Lambda^{\prime}\Sigma^{-1}\Lambda = 𝑴 - 𝑴(𝑰 _ {r} + 𝑴)^{-1}𝑴 = 𝑴(𝑰 _ {r} + 𝑴)^{-1} = 𝑰 _ {r} - (𝑰 _ {r} + 𝑴)^{-1}$, so the conditional bias $(\Lambda^{\prime}\Sigma^{-1}\Lambda - 𝑰 _ {r})F _ {i} = -(𝑰 _ {r} + 𝑴)^{-1}F _ {i} \ne 0$ whenever $F _ {i} \ne 0$. (2) *Unconditional MSE*: Using $𝔼[X _ {i}X _ {i}^{\prime}] = \Sigma$ and $𝔼[F _ {i}X _ {i}^{\prime}] = 𝔼[F _ {i}(\Lambda F _ {i} + u _ {i})^{\prime}] = \Lambda^{\prime}$, expanding $(F _ {i}^{\ast} - F _ {i})(F _ {i}^{\ast} - F _ {i})^{\prime} = (\Lambda^{\prime}\Sigma^{-1}X _ {i} - F _ {i})(\Lambda^{\prime}\Sigma^{-1}X _ {i} - F _ {i})^{\prime}$ in expectation gives $\mathop{\mathrm{MSE}}\nolimits(F _ {i}^{\ast}) = \Lambda^{\prime}\Sigma^{-1}\Sigma\Sigma^{-1}\Lambda - \Lambda^{\prime}\Sigma^{-1}\Lambda - \Lambda^{\prime}\Sigma^{-1}\Lambda + 𝑰 _ {r} = 𝑰 _ {r} - \Lambda^{\prime}\Sigma^{-1}\Lambda = 𝑰 _ {r} - \Lambda^{\prime}(\Lambda\Lambda^{\prime} + \Psi)^{-1}\Lambda = (𝑰 _ {r} + 𝑴)^{-1}$ (correcting the printed $\Lambda^{\prime}\Lambda + \Psi$). (3) *Strict positive-definite dominance*: Comparing with $\mathop{\mathrm{MSE}}\nolimits(\widehat{F} _ {i}) = 𝑴^{-1}$ from `Result (11.13 mean and variance of idealized Bartlett factor estimator)`, we obtain $\mathop{\mathrm{MSE}}\nolimits(\widehat{F} _ {i}) - \mathop{\mathrm{MSE}}\nolimits(F _ {i}^{\ast}) = 𝑴^{-1} - (𝑰 _ {r} + 𝑴)^{-1} = 𝑴^{-1}((𝑰 _ {r} + 𝑴) - 𝑴)(𝑰 _ {r} + 𝑴)^{-1} = 𝑴^{-1}(𝑰 _ {r} + 𝑴)^{-1} = (𝑴 + 𝑴^{2})^{-1} \gt 0$ strictly positive definite since $𝑴 \gt 0$ implies $𝑴 + 𝑴^{2} \gt 0$.

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 917-917; manuscript p. 324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1919-L2281)
