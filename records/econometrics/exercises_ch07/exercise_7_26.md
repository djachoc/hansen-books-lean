[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.26

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.26** Take the regression model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X=x\right] & =\sigma^{2}(x)
    \end{aligned}
$$

with $X \in ℝ^{k}$. Assume that $ℙ[e=0]=0$. Consider the infeasible estimator

$$
    \widetilde{\beta}=\left(\sum _ {i=1}^{n} \mkern0mu e _ {i}^{-2} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu e _ {i}^{-2} X _ {i} Y _ {i}\right) .
$$

This is a WLS estimator using the weights $e _ {i}^{-2}$.

(a) Find the asymptotic distribution of $\widetilde{\beta}$.

(b) Contrast your result with the asymptotic distribution of infeasible GLS.

**Note (addendum).** The only condition placed on the weights eᵢ⁻² is P[e = 0] = 0, which does not make their moments finite. If e has a continuous density that is positive at zero (normal errors, for example), then E[e⁻²] is infinite and the usual law of large numbers and central limit argument does not apply. The asymptotic distribution asked for therefore needs additional moment assumptions, such as E[‖X‖² e⁻²] < ∞, which the answer should state.

**Note (addendum).** Mathematical completion (problem hypotheses): Beyond finite inverse-error moments $𝔼[\Vert X\Vert^{2}e^{-2}] \lt \infty$ noted in the addendum, assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, positive definiteness $𝔼[e^{-2}XX'] \gt 0$, and inverse-error orthogonality $𝔼[X e^{-1}] = 0$ (for example via conditional symmetry $e \mid X \stackrel{d}{=} -e \mid X$, since $𝔼[e \mid X] = 0$ alone does not imply $𝔼[e^{-1} \mid X] = 0$) for $\widetilde{\beta}$ in part (a), together with $\sigma^{2}(X) \gt 0$ a.s. and $𝔼[\sigma^{-2}(X)XX'] \gt 0$ for infeasible GLS in part (b).

**Note.** The comparison requested in part (b) uses infeasible generalized least squares. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1604-1624; manuscript p. 194.
