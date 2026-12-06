[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.9

**Depends on:** Definition (2.30 potential outcomes with covariates)

**Statement.**
**Definition 2.9 Conditional Independence Assumption (CIA)**. Conditional on $X$, the random variables $D$ and $U$ are statistically independent.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`Causalean` / Kallenberg (2021, Chapter 8)), conditional independence $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ on $(\Omega, ℱ, ℙ)$ means that for all Borel sets $A \in ℬ(ℝ)$ and $B \in ℬ(ℝ^{\ell})$, $ℙ[D \in A,\thinspace U \in B \mid X] = ℙ[D \in A \mid X]\thinspace ℙ[U \in B \mid X]$ $ℙ$-almost surely (where $ℙ[E \mid X] := 𝔼[\mathbb{1} _ {E} \mid X]$); for binary $D \in \lbrace0, 1\rbrace$, this is equivalent to $ℙ[D = 1 \mid X, U] = ℙ[D = 1 \mid X]$ $ℙ$-almost surely. Because $Y(d) = h(d, X, U)$ is $\sigma(X, U)$-measurable for $d \in \lbrace0, 1\rbrace$, $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ implies conditional unconfoundedness $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D \mid X$ (Rosenbaum and Rubin (1983); Tsiatis (2006, Section 13.3)). Note that $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ neither implies nor is implied by marginal independence $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U$.

**Note.** In this model D denotes treatment, X the observed covariates, and U the unobserved component. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1767-1767; manuscript p. 52.

**Note (references).** (1) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1) (2) Rosenbaum, Paul R. and Donald B. Rubin (1983): “The central role of the propensity score in observational studies for causal effects,” *Biometrika*, 70, 41-55. · [DOI 10.1093/biomet/70.1.41](https://doi.org/10.1093/biomet/70.1.41) (3) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7
