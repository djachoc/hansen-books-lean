[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.4 likelihood analog principle)

**Depends on:** Theorem 10.2, Theorem 10.1, Definition (10.4 average log likelihood)

**Regime.** Correctly specified i.i.d. model, inherited: Theorem 10.2.

**Delivers.** The MLE is the sample analog of the population maximizer.

**Statement.**
In this sense the MLE $\widehat{\theta}$ is an analog estimator of $\theta _ {0}$ as $\theta _ {0}$ maximizes $\ell(\theta)$ and $\widehat{\theta}$ maximizes the sample analog $\bar{\ell} _ {n}(\theta)$.

**Proof.**
This shows that that the true parameter $\theta _ {0}$ maximizes the expectation of the log density.
The sample analog of $\ell(\theta)$ is the average log-likelihood

$$
    \bar{\ell} _ {n}(\theta)=\frac{1}{n} \ell _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right)
$$

which has maximizer $\widehat{\theta}$, because normalizing by $n^{-1}$ does not alter the maximizer.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ (so $u \mapsto n^{-1}u$ is strictly increasing on $[-\infty, \infty)$ and $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \bar{\ell} _ {n}(\theta) = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta){}$), non-emptiness of the sample argmax set, and the hypotheses of `Theorem 10.2` ($𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ and point identification $P _ {\theta} = P _ {\theta _ {0}} \implies \theta = \theta _ {0}$) so $\theta _ {0}$ uniquely maximizes $\ell(\theta)$; equivalently, setting $\rho(X, \theta) = -\log f(X \mid \theta)$ casts the MLE as an M-estimator in Newey and McFadden (1994, Definition (the extremum estimator)) and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** The argument after Theorem 10.2 includes the definition of the average log-likelihood and explains why dividing by n preserves its maximizer. Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 182-182; proof lines 174-181; manuscript p. 196.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L282-L313)
