[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.12 asymptotically pivotal statistic)

**Depends on:** Definition (7.12 t-statistic)

**Statement.**
Thus the asymptotic distribution of the t-ratio $T(\theta)$ is standard normal.
Since this distribution does not depend on the parameters we say that $T(\theta)$ is **asymptotically pivotal**. In finite samples $T(\theta)$ is not necessarily pivotal but the property means that the dependence on unknowns diminishes as $n$ increases.

**Note (addendum).** Mathematical completion: Relative to a statistical model class $𝒫$ and parameter functional $\theta : 𝒫 \to \Theta$, a statistic $T _ {n}(\theta(P))$ is *exact pivotal* on $𝒫$ if the finite-sample law $ℙ _ {P} \circ T _ {n}(\theta(P))^{-1}$ does not depend on $P \in 𝒫$ (as holds for the homoskedastic $t$-ratio $T \sim t _ {n-k}$ in the normal regression model, `Theorem 5.8`), and *asymptotically pivotal* on $𝒫$ if there exists a single fixed probability measure $\mu _ {0}$ independent of $P$ (here $\mu _ {0} = \mathrm{N}(0, 1){}$) such that $T _ {n}(\theta(P)) \xrightarrow{d} \mu _ {0}$ under $ℙ _ {P}$ for every $P \in 𝒫$.

**Note.** Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 908-909; manuscript p. 179.
