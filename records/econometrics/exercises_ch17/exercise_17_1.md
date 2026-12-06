[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.1

**Depends on:** Assumption 17.1, Definition (17.4 pooled regression model and estimator), Definition (17.6 random effects GLS estimator and cluster-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.1**

(a) Show (17.11) and (17.12).
(b) Show (17.13).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \mkern0mu \Omega _ {i}^{-1} 𝑿 _ {i}\right)^{-1} \sigma _ {\varepsilon}^{2} . \qquad (17.11)
$$

$$
    𝑽 _ {\text {pool }}=\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1} . \qquad (17.12)
$$

$$
    𝑽 _ {\text {gls }} \leq 𝑽 _ {\text {pool }} \qquad (17.13)
$$

**Note (addendum).** Part (a) asks to show (17.11) and (17.12), but as printed in Section 17.6 both formulas sum over $i = 1, \ldots, n$ instead of $i = 1, \ldots, N$, and (17.12) carries an erroneous inverse exponent $^{-1}$ on its middle factor $\sum _ {i=1}^{N} 𝑿 _ {i}^{\prime} \Omega _ {i} 𝑿 _ {i}$ while omitting the scalar factor $\sigma _ {\varepsilon}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to the corrections to (17.11) and (17.12) (summing over $i = 1, \dots, N$, removing $^{-1}$ on $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}𝑿 _ {i}$, and multiplying (17.12) by $\sigma _ {\varepsilon}^{2}$), assume $\sigma _ {\varepsilon}^{2} \gt 0$, $\sigma _ {u}^{2} \ge 0$, full column rank $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} \gt 𝟎$, and `Assumption 17.1` strengthened to condition on the full-sample regressor matrix $𝑿$ with cross-individual conditional uncorrelatedness $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$, interpreting $\le$ in (17.13) in the Loewner positive semidefinite order.

**Note.** Asks for a proof of equations (17.11), (17.12), and Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2406-2409; manuscript p. 651.
