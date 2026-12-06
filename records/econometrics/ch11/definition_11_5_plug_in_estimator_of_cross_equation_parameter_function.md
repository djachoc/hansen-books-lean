[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.5 plug-in estimator of cross-equation parameter function)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Statement.**
Sometimes we are interested in parameters $\theta=r\left(\beta _ {1}, \ldots, \beta _ {m}\right)=r(\beta)$ which are functions of the coefficients from multiple equations. In this case the least squares estimator of $\theta$ is $\widehat{\theta}=r(\widehat{\beta})$.

**Note (addendum).** Mathematical completion: When $r : U \to ℝ^{q}$ is defined only on an open subset $U \subseteq ℝ^{\bar{k}}$ containing the true parameter $\beta$ (for example, cross-equation ratios $\beta _ {1\ell}/\beta _ {2\ell}$ where $\beta _ {2\ell} \ne 0$), extend $r$ Borel-measurably to all of $ℝ^{\bar{k}}$ in `Mathlib` / `StatLean` so that $\widehat{\theta} = r(\widehat{\beta})$ is a well-defined measurable random vector at every finite $n$, with $ℙ(\widehat{\beta} \in U) \to 1$ whenever $\widehat{\beta} \xrightarrow{p} \beta \in U$.

**Note.** Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 379-379; manuscript p. 312.
