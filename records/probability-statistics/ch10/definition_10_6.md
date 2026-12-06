[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.6

**Depends on:** Definition (10.7 efficient score)

**Statement.**
**Definition 10.6** The **Fisher information** is the variance of the efficient score:

$$
    ℐ _ {\theta}=𝔼\left[S S^{\prime}\right] .
$$

**Note (addendum).** Mathematical completion: Finiteness of $ℐ _ {\theta} = 𝔼[SS'] \in ℝ^{m \times m}$ requires $𝔼\Vert S\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(ℐ _ {\theta}) \lt \infty$ (by `Theorem 4.11`, $\vert 𝔼[S _ {j}S _ {k}]\vert \le (𝔼[S _ {j}^{2}]𝔼[S _ {k}^{2}])^{1/2} \le 𝔼\Vert S\Vert^{2}$), under which $ℐ _ {\theta}$ is symmetric positive semidefinite ($𝒂'ℐ _ {\theta}𝒂 = 𝔼[(𝒂'S)^{2}] \ge 0$ for all $𝒂 \in ℝ^{m}$, and strictly positive definite iff $ℙ(𝒂'S = 0) \lt 1$ for every $𝒂 \ne 0$). Note that the outer-product definition $𝔼[S S']$ equals $\mathop{\mathrm{var}}\nolimits[S] = 𝔼[SS'] - 𝔼[S]𝔼[S]'$ if and only if $𝔼[S] = 0$: equality holds under the regularity conditions of `Theorem 10.4` (and at an interior pseudo-true maximizer under dominated differentiation, matching `hansen_2022_econometrics :: Definition (22.6 score covariance matrix)`), whereas in non-regular models with $𝔼[S] \ne 0$ (such as $U[0, \theta]$, where $𝔼[S] = -1/\theta _ {0}$, $𝔼[S^{2}] = 1/\theta _ {0}^{2}$, and $\mathop{\mathrm{var}}\nolimits[S] = 0$) the two matrices differ.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 481-485; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
