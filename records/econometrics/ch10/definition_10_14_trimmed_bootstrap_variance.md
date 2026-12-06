[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.14 trimmed bootstrap variance)

**Depends on:** Definition (10.13 normalized bootstrap variance estimator)

**Statement.**
In these cases it is preferred to use a trimmed estimator of bootstrap variance. Let $\tau _ {n} \rightarrow \infty$ be a sequence of positive trimming numbers satisfying $\tau _ {n}=O\left(e^{n / 8}\right)$. Define the trimmed statistic

$$
    Z _ {n}^{\ast \ast}=Z _ {n}^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace .
$$

The trimmed bootstrap estimator of variance is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\text {boot }, \mathrm{B}, \tau} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z _ {n}^{\ast \ast}(b)-Z _ {n}^{\ast \ast}\right)\left(Z _ {n}^{\ast \ast}(b)-Z _ {n}^{\ast \ast}\right)^{\prime} \cr
    Z _ {n}^{\ast \ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast \ast}(b) .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the trimmed bootstrap estimator of variance, the average of the $B$ trimmed draws is printed with the same symbol $Z _ {n}^{\ast \ast}$ as a single trimmed draw: on the left of the second line and as the term subtracted in both factors of the first line. Read it there with a bar, $\bar{Z} _ {n}^{\ast \ast}=\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast \ast}(b)$.

**Note (addendum).** Mathematical completion: Note carefully that under the minimal second-moment hypothesis $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ of `Theorem 10.7`, the growth rate $\tau _ n = O(e^{n/8})$ permitted here is valid when $h(Y _ 1)$ is bounded (or sub-Gaussian with small variance relative to the local smoothness radius $\eta$), whereas under $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ alone the sharp admissible rate proved by Bernstein's inequality in `Theorem 10.12` is $\tau _ n = O(\exp(c n^{1/2}))$ for any $c \gt 0$ (which includes every polynomial schedule $\tau _ n = c _ 0 n^\kappa$, ${\kappa \gt 0}$, used in practice); for every finite $\tau _ n \gt 0$, $\Vert Z _ n^{\ast\ast}\Vert \le \tau _ n$ deterministically, ensuring all conditional moments of $Z _ n^{\ast\ast}$ exist and are bounded by $\tau _ n^r$ on every sample.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 707-720; manuscript p. 276.
