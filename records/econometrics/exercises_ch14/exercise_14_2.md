[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.2

**Depends on:** Definition (14.9 information set and conditional expectation), Definition 14.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.2** Show that if $\left(e _ {t}, ℱ _ {t}\right)$ is a MDS and $X _ {t}$ is $ℱ _ {t}$-measurable then $u _ {t}=X _ {t-1} e _ {t}$ is a MDS.

**Note (addendum).** Mathematical completion (problem hypotheses): By `Definition 14.4`, showing $(u _ t, ℱ _ t)$ is a martingale difference sequence additionally requires $(ℱ _ t)$ to be a nested filtration ($ℱ _ {t-1} \subseteq ℱ _ t$) and $u _ t = X _ {t-1}e _ t$ to be integrable ($𝔼\vert X _ {t-1}e _ t\vert \lt \infty$ for all $t$, satisfied e.g. if $𝔼[X _ {t-1}^2] \lt \infty$ and $𝔼[e _ t^2] \lt \infty$, or if $X _ {t-1}$ is bounded), since conditional expectation $𝔼[u _ t \mid ℱ _ {t-1}]$ (`Theorem 2.13`) requires $u _ t \in L^1(\Omega, ℱ, ℙ)$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2659-2659; manuscript p. 508.
