[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.7 asymptotic confidence interval for threshold)

**Depends on:** Definition (23.3 nested minimization and concentrated criterion), Definition (23.7 threshold regression model)

**Statement.**
Based on test inversion a valid $1-\alpha$ asymptotic confidence interval for $\gamma$ is the set of F statistics which are less than $c _ {1-\alpha}$ and equals

$$
    C _ {1-\alpha}=\left\lbrace\gamma: \frac{n\left(S _ {n}^{\ast}(\gamma)-S _ {n}^{\ast}(\widehat{\gamma})\right)}{S _ {n}^{\ast}(\widehat{\gamma})} \leq c _ {1-\alpha}\right\rbrace=\left\lbrace\gamma: S _ {n}^{\ast}(\gamma) \leq S _ {n}^{\ast}(\widehat{\gamma})\left(1+\frac{c _ {1-\alpha}}{n}\right)\right\rbrace .
$$

This is constructed numerically by grid search.

**Note (addendum).** Mathematical completion: Algebraic equality of the two representations of $C _ {1-\alpha}$ requires $S _ {n}^{\ast}(\widehat{\gamma}) \gt 0$ (which holds w.p.a. 1 whenever $\sigma^{2} = 𝔼[e^{2}] \gt 0$, since $S _ {n}^{\ast}(\widehat{\gamma}) \xrightarrow{p} \sigma^{2} \gt 0$). Because $\gamma \mapsto \mathbb{1}\lbrace Q _ {i} \ge \gamma\rbrace$ is left-continuous and constant on each half-open order-statistic interval $(Q _ {(j-1)}, Q _ {(j)}]$, $S _ {n}^{\ast}(\gamma)$ is a non-convex step function on $\Gamma$: consequently, unlike symmetric Wald intervals, the inverted likelihood-ratio sublevel set $C _ {1-\alpha} \subset \Gamma$ is a finite union of half-open intervals $(Q _ {(j-1)}, Q _ {(j)}] \cap \Gamma$ that can be strongly asymmetric around $\widehat{\gamma}$ or disconnected in finite samples, while under the hypotheses of `Result (23.7 asymptotic distribution of threshold F statistic)` continuity of $x \mapsto (1 - e^{-x/2})^{2}$ on $[0, \infty)$ ensures exact asymptotic coverage $\lim _ {n \to \infty}ℙ[\gamma _ {0} \in C _ {1-\alpha}] = ℙ[\xi \le c _ {1-\alpha}] = 1 - \alpha$.

**Note.** Constructed by inverting the F test of $ℍ _ {0}: \gamma = \gamma _ {0}$ using the quantile $c _ {1-\alpha} = -2\log(1 - \sqrt{1-\alpha})$ from Result (23.7 asymptotic distribution of threshold F statistic). Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 380-386; manuscript p. 783.
