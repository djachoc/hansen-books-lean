[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.3

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.3** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. Let $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$ where $\widetilde{\beta}$ is consistent for $\beta$ (e.g. a GMM estimator with some weight matrix). An estimator of the optimal GMM weight matrix is

$$
    \widehat{𝑾}=\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)^{-1} .
$$

Show that $\widehat{𝑾} \underset{p}{\longrightarrow} \Omega^{-1}$ where $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. ($Y _ {i} \in ℝ$, $X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$) with finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, and $𝔼\Vert Z\Vert^{4} \lt \infty$ (ensuring $\Omega = 𝔼[ZZ^{\prime}e^{2}]$ is finite and residual estimation error is controlled), together with strict positive definiteness ${\Omega \gt 0}$ so that $\Omega^{-1}$ exists and $\widehat{𝑾}$ is invertible w.p.a. 1.

**Note.** Used in the proof of Theorem 13.7 to establish consistency of the two-step optimal weight matrix estimator. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1028-1034; manuscript p. 437.
