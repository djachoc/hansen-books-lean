[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.3

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.3** Show that $\mathop{\mathrm{var}}\nolimits\left[\dot{X} _ {i t}\right] \leq \mathop{\mathrm{var}}\nolimits\left[X _ {i t}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $T _ {i} = \vert S _ {i}\vert \ge 1$ is deterministic (or condition on $S _ {i}$) with finite second moments $𝔼\Vert X _ {it}\Vert^{2} \lt \infty$ for all $t \in S _ {i}$, interpreting $\le$ in the Loewner positive semidefinite sense when $X _ {it} \in ℝ^{k}$. Note an omitted symmetry/averaging premise: at a *single* fixed period $t \in S _ {i}$, the pointwise inequality $\mathop{\mathrm{var}}\nolimits[\dot{X} _ {it}] \le \mathop{\mathrm{var}}\nolimits[X _ {it}]$ requires an exchangeability or equicorrelated-covariance condition across $s \in S _ {i}$ (such as $\mathop{\mathrm{var}}\nolimits[X _ {is}] = \boldsymbol{\Sigma} _ {X,i}$ and $\mathop{\mathrm{cov}}\nolimits[X _ {is}, X _ {ir}] = \boldsymbol{\Gamma} _ {X,i}$ for all $s \ne r$ in $S _ {i}$), whereas without temporal symmetry the inequality holds unconditionally when summed or averaged across $t \in S _ {i}$, i.e. $\sum _ {t \in S _ {i}}\mathop{\mathrm{var}}\nolimits[\dot{X} _ {it}] \le \sum _ {t \in S _ {i}}\mathop{\mathrm{var}}\nolimits[X _ {it}]$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2413-2413; manuscript p. 651.
