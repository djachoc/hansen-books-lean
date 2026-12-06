[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.2

**Depends on:** Definition (2.8 CEF error), Definition 2.1

**Statement.**
**Definition 2.2** If $𝔼\left[e^{2}\right]\lt\infty$, the **conditional variance** of the regression error $e$ given $X=x$ is

$$
    \sigma^{2}(x)=\mathop{\mathrm{var}}\nolimits[e \mid X=x]=𝔼\left[e^{2} \mid X=x\right] .
$$

The conditional variance of $e$ treated as a random variable is $\mathop{\mathrm{var}}\nolimits[e \mid X]=\sigma^{2}(X)$.

**Note (addendum).** Mathematical completion: Implicitly requires $𝔼\vert Y\vert \lt \infty$ (so that $m(X) = 𝔼[Y \mid X]$ and $e = Y - m(X)$ exist and satisfy $𝔼[e \mid X] = 0$ $ℙ$-a.s. by `Theorem 2.4` part 1) in addition to $𝔼[e^{2}] \lt \infty$; under both conditions, $e^{2} \in L^{1}(ℙ)$, so `Theorem 2.13` defines $\sigma^{2}(X) = 𝔼[e^{2} \mid X] \in L^{1}(ℙ)$ ($ℙ$-a.s. nonnegative) and $\mathop{\mathrm{var}}\nolimits[e \mid X] = 𝔼[(e - 𝔼[e \mid X])^{2} \mid X] = 𝔼[e^{2} \mid X] = \mathop{\mathrm{var}}\nolimits[Y \mid X]$ $ℙ$-almost surely.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 566-572; manuscript p. 26.
