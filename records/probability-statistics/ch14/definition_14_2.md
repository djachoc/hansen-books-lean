[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.2

**Depends on:** Definition 14.1

**Statement.**
**Definition 14.2** The **coverage probability** of an interval estimator $C=[L, U]$ is the probability that the random interval contains the true $\theta$. This is $ℙ[L \leq \theta \leq U]=ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: In the frequentist probability $ℙ[L \le \theta \le U] = ℙ[\theta \in C]$ (Neyman (1937); `hansen_2022_econometrics :: Definition (5.10 confidence interval and coverage probability)`; `hansen_2022_econometrics :: Definition (7.13 coverage probability)`), the target parameter $\theta = \theta(F) \in ℝ$ is a deterministic functional $\theta : ℱ \to ℝ$ of the true data-generating distribution $F \in ℱ$ (not a random variable, in contrast to Bayesian posterior credible probability), whereas $L = L(X)$ and $U = U(X)$ are random statistics evaluated under the sample pushforward law $ℙ _ {F}$ induced by $F$. Coverage probability is therefore the distribution-indexed map $F \mapsto ℙ _ {F}[L(X) \le \theta(F) \le U(X)] \in [0, 1]$: in a semiparametric model or parametric model with nuisance parameters, $\theta(F)$ does not uniquely determine $F$, so $ℙ _ {F}[\theta(F) \in C]$ generally varies across the null fiber $ℱ _ {\theta _ {0}} = \lbrace F \in ℱ : \theta(F) = \theta _ {0}\rbrace$ unless $C$ is constructed from an exact pivot over $ℱ _ {\theta _ {0}}$, and reduces to $\vartheta \mapsto ℙ _ {\vartheta}[L(X) \le \vartheta \le U(X)]$ only when $ℱ = \lbrace P _ {\vartheta} : \vartheta \in \Theta\rbrace$ has no nuisance parameters. Note also that on any realization with $L(X) \gt U(X)$, both $C(X) = [L(X), U(X)]$ and $\lbrace L(X) \le \theta(F) \le U(X)\rbrace$ are empty.

**Note.** The following paragraph says that the coverage probability generally depends on the distribution F. Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 15-15; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)
