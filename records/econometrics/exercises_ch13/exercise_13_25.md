[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.25

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.25** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ where $X$ contains an intercept so $𝔼[e]=0$. An enterprising econometrician notices that this implies the $n$ moment conditions

$$
    𝔼\left[e _ {i}\right]=0, i=1, \ldots, n .
$$

Given an $n \times n$ weight matrix $𝑾$, this implies a GMM criterion

$$
    J(\beta)=(𝒀-𝑿 \beta)^{\prime} 𝑾(𝒀-𝑿 \beta) .
$$

(a) Under i.i.d. sampling, show that the efficient weight matrix is $𝑾=\sigma^{-2} 𝑰 _ {n}$ where $\sigma^{2}=𝔼\left[e^{2}\right]$.
(b) Using the weight matrix $𝑾=\sigma^{-2} 𝑰 _ {n}$ find the GMM estimator $\widehat{\beta}$ that minimizes $J(\beta)$.
(c) Find a simple expression for the minimized criteria $J(\widehat{\beta})$.
(d) Theorem 13.14 says that criterion such as $J(\widehat{\beta})$ are asymptotically $\chi _ {\ell-k}^{2}$ where $\ell$ is the number of moments. While the assumptions of Theorem 13.14 do not apply to this context, what is $\ell$ here? That is, which $\chi^{2}$ distribution is the asserted asymptotic distribution?
(e) Does the answer in (d) make sense? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $n \gt k$, full sample design rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $0 \lt \sigma^{2} = 𝔼[e _ {i}^{2}] \lt \infty$ (treating $𝑿$ as conditioned on when interpreting $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ in part (a), or unconditionally $𝔼[𝒆𝒆^{\prime}] = \sigma^{2}𝑰 _ {n}$ under i.i.d. zero-mean errors).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1186-1202; manuscript p. 441.
