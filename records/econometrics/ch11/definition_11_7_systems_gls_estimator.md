[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.7 systems GLS estimator)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
Consider the systems regression model under the conditional expectation and homoskedasticity assumptions

$$
    \begin{aligned}
    Y & =\bar{X} \beta+e  \qquad (11.15)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e e^{\prime} \mid X\right] & =\Sigma .
    \end{aligned}
$$

Since the errors are correlated across equations we consider estimation by Generalized Least Squares (GLS). To derive the estimator, premultiply (11.15) by $\Sigma^{-1 / 2}$ so that the transformed error vector is i.i.d. with covariance matrix $𝑰 _ {m}$. Then apply least squares and rearrange to find

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

(see Exercise 11.9). Another approach is to take the vector representation

$$
    𝒀=\overline{𝑿} \beta+𝒆
$$

and calculate that the equation error $𝒆$ has variance $𝔼\left[𝒆 𝒆^{\prime}\right]=𝑰 _ {n} \otimes \Sigma$. Premultiply the equation by $𝑰 _ {n} \otimes$ $\Sigma^{-1 / 2}$ so that the transformed error has covariance matrix $𝑰 _ {n m}$ and then apply least squares to find

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀\right) \qquad (11.17)
$$

(see Exercise 11.10).

**Note (addendum).** Mathematical completion: Well-posedness of (11.16) and (11.17) requires $\Sigma \in ℝ^{m \times m}$ to be symmetric positive definite (${\Sigma \gt 0}$, so the symmetric square root $\Sigma^{-1/2} \gt 0$ exists by `Definition (A.13 matrix square root)` and $𝑰 _ {n} \otimes \Sigma \gt 0$ with $(𝑰 _ {n} \otimes \Sigma)^{-1/2} = 𝑰 _ {n} \otimes \Sigma^{-1/2}$ by `Theorem A.7` parts 2, 7, and 8; Horn and Johnson (1991, Theorem 4.2.12)) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ for all $j = 1, \dots, m$, which suffices for $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \gt 0$ because $c^{\prime}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i})c = \Vert(𝑰 _ {n} \otimes \Sigma^{-1/2})\overline{𝑿}c\Vert^{2} \ge \lambda _ {\max}(\Sigma)^{-1}\Vert\overline{𝑿}c\Vert^{2} \gt 0$ for every $c \in ℝ^{\bar{k}} \setminus \lbrace0\rbrace$). Note two precision points in the text: under (11.15) and mutual independence across $i = 1, \dots, n$, the transformed errors $\tilde{e} _ {i} := \Sigma^{-1/2}e _ {i}$ satisfy $𝔼[\tilde{e} _ {i} \mid X _ {i}] = 0$ and $𝔼[\tilde{e} _ {i}\tilde{e} _ {i}^{\prime} \mid X _ {i}] = 𝑰 _ {m}$ (conditionally homoskedastic and uncorrelated across $i$, though not necessarily identically distributed beyond second moments unless $(e _ {i} \mid X _ {i})$ is), and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿 _ {\mathrm{all}}] = 𝑰 _ {n} \otimes \Sigma$ implies by the Gauss–Markov theorem (`Theorem 4.4` applied to $(𝑰 _ {n} \otimes \Sigma^{-1/2})𝒀 = (𝑰 _ {n} \otimes \Sigma^{-1/2})\overline{𝑿}\beta + (𝑰 _ {n} \otimes \Sigma^{-1/2})𝒆$) that $\widehat{\beta} _ {\mathrm{gls}}$ is the exact finite-sample BLUE conditional on $𝑿 _ {\mathrm{all}}$ with $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{gls}} \mid 𝑿 _ {\mathrm{all}}] = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i})^{-1}$.

**Note.** Exercises 11.9 and 11.10 ask the reader to verify that premultiplying by Sigma^{-1/2} and I_n otimes Sigma^{-1/2} yields (11.16) and (11.17). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 426-454; manuscript p. 313.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X
