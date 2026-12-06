[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.2 population linear projection)

**Depends on:** none

**Statement.**
In Section 2.18 we derived and discussed the best linear predictor of $Y$ given $X$ for a pair of random variables $(Y, X) \in ℝ \times ℝ^{k}$ and called this the linear projection model. We are now interested in estimating the parameters of this model, in particular the projection coefficient

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (3.1)
$$

The linear projection model applies to the random variables $(Y, X)$. This is the probability model described in Section 2.18. The model is

$$
    Y=X^{\prime} \beta+e \qquad (3.2)
$$

where the linear projection coefficient $\beta$ is defined as

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

the minimizer of the expected squared error

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (3.4)
$$

The coefficient has the explicit solution (3.1).

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, well-posedness of $S(b) = 𝔼[(Y - X^{\prime}b)^{2}] \lt \infty$ for all $b \in ℝ^{k}$ and existence and uniqueness of the population minimizer $\beta = (𝔼[XX^{\prime}])^{-1}𝔼[XY]$ in (3.1)–(3.4) require $(Y, X) : \Omega \to ℝ \times ℝ^{k}$ to be Borel measurable with finite second moments $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert _ {2}^{2} \lt \infty$ (`MemLp` of order ${2}$ in `Mathlib`) and positive definite regressor second-moment matrix $𝔼[XX^{\prime}] \gt 0$ (`Assumption 2.1` and `Theorem 2.9`); if $𝔼[XX^{\prime}] \ge 0$ is singular ($\det 𝔼[XX^{\prime}] = 0$), $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} S(b) = \lbrace b \in ℝ^{k} : 𝔼[XX^{\prime}]b = 𝔼[XY]\rbrace$ is an infinite affine subspace although the best linear predictor $X^{\prime}b$ remains $ℙ$-a.s. unique.

**Note.** The population model and coefficient are recalled from Section 2.18. Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 11-15, 32-50; manuscript p. 61-62.
