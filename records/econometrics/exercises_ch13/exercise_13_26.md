[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.26

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.26** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$ and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$. An econometrician more enterprising than the one in previous question notices that this implies the $n k$ moment conditions

$$
    𝔼\left[X _ {i} e _ {i}\right]=0, i=1, \ldots, n .
$$

We can write the moments using matrix notation as $𝔼\left[\overline{𝑿}^{\prime}(𝒀-𝑿 \beta)\right]$ where

$$
    \overline{𝑿}=\left(\begin{array}{cccc}
    X _ {1}^{\prime} & 0 & \cdots & 0 \cr
    0 & X _ {2}^{\prime} & & 0 \cr
    \vdots & \vdots & & \vdots \cr
    0 & 0 & \cdots & X _ {n}^{\prime}
    \end{array}\right) .
$$

Given an $n k \times n k$ weight matrix $𝑾$ this implies a GMM criterion

$$
    J(\beta)=(𝒀-𝑿 \beta)^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime}(𝒀-𝑿 \beta) .
$$

(a) Calculate $\Omega=𝔼\left[\overline{𝑿}^{\prime} 𝒆 𝒆^{\prime} \overline{𝑿}\right]$.
(b) The econometrician decides to set $𝑾=\Omega^{-}$, the Moore-Penrose generalized inverse of $\Omega$. (See Section A.6.) Note: A useful fact is that for a vector $𝒂,\left(𝒂 𝒂^{\prime}\right)^{-}=𝒂 𝒂^{\prime}\left(𝒂^{\prime} 𝒂\right)^{-2}$.
(c) Find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(d) Find a simple expression for the minimized criterion $J(\widehat{\beta})$.
(e) Comment on whether the $\chi^{2}$ approximation from Theorem 13.14 is appropriate for $J(\widehat{\beta})$.

**Note (addendum).** Part (a) writes $\Omega = 𝔼[\overline{𝑿}^{\prime}𝒆𝒆^{\prime}\overline{𝑿}]$ unconditionally, which under i.i.d. sampling with $𝔼[e^{2} \mid X] = \sigma^{2}$ equals the full-rank block-diagonal matrix $\sigma^{2}(𝑰 _ {n} \otimes 𝔼[XX^{\prime}])$. Part (b)'s rank-one Moore-Penrose inverse identity $(𝒂𝒂^{\prime})^{-} = 𝒂𝒂^{\prime}(𝒂^{\prime}𝒂)^{-2}$ applies instead to the conditional variance $𝔼[\overline{𝑿}^{\prime}𝒆𝒆^{\prime}\overline{𝑿} \mid 𝑿] = \sigma^{2}\overline{𝑿}^{\prime}\overline{𝑿} = \sigma^{2}\mathop{\mathrm{diag}}\nolimits(X _ {1}X _ {1}^{\prime}, \ldots, X _ {n}X _ {n}^{\prime})$, treating $𝑿$ as conditioned on.

**Note (addendum).** Mathematical completion (problem hypotheses): Supplementing the addendum on conditional vs unconditional $\Omega$, assume $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\sigma^{2} \gt 0$, and $X _ {i} \ne 0$ for every $i = 1, \dots, n$ (guaranteed when $X _ {i}$ includes an intercept, so $X _ {i}^{\prime}X _ {i} \gt 0$ and $(X _ {i}X _ {i}^{\prime})^{-} = X _ {i}X _ {i}^{\prime}(X _ {i}^{\prime}X _ {i})^{-2}$ is well-defined for every observation in part (b)).

**Note.** Section A.6 defines the Moore-Penrose generalized inverse. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1204-1231; manuscript p. 441.
