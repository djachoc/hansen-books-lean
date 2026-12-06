[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.21

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.21** The **moment generating function (MGF)** of $X$ is $M(t)=𝔼[\exp (t X)]$.

**Note (addendum).** Mathematical completion: Because $\exp(tX) \gt 0$ everywhere on $S$ for every $t \in ℝ$, $M(t) \in (0, \infty]$ is always well-defined in the extended sense of Definition 2.23 ($I _ {2} = 0$), with $M(0) = 𝔼[1] = 1$ (`ProbabilityTheory.mgf` in Mathlib). Moreover, the effective convergence domain $𝒟 _ {M} := \lbrace t \in ℝ : M(t) \lt \infty\rbrace$ (`ProbabilityTheory.integrableExpSet` in Mathlib) is always an *interval* containing ${0}$: if $t _ {1}, t _ {2} \in 𝒟 _ {M}$ and $t = \lambda t _ {1} + (1 - \lambda)t _ {2}$ with $\lambda \in [0, 1]$, convexity of $u \mapsto e^{u}$ implies $e^{tX} \le \lambda e^{t _ {1}X} + (1 - \lambda)e^{t _ {2}X}$, so $M(t) \le \lambda M(t _ {1}) + (1 - \lambda)M(t _ {2}) \lt \infty$ (and for $t \gt 0$, Markov's inequality yields the Chernoff tail bound $ℙ[X \ge x] \le e^{-tx}M(t)$; see companion `hansen_2022_econometrics :: Result (Markov's Inequality (strong form) B.37)` and `hansen_2022_econometrics :: Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`). However, $𝒟 _ {M}$ may be the singleton ${\lbrace0\rbrace}$ (e.g., Cauchy) or a half-line $(-\infty, 0]$ (e.g., lognormal or right-Pareto); the distribution-characterization and moment-differentiation properties in Section 2.23 require ${0}$ to lie in the *interior* of $𝒟 _ {M}$, i.e., $M(t) \lt \infty$ for all $t \in (-t _ {0}, t _ {0})$ for some $t _ {0} \gt 0$.

**Note.** The section assumes the MGF is finite when it is used. Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1139-1139; manuscript p. 48.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
