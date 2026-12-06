[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.8

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.8** Verify that $\widehat{\sigma} _ {\varepsilon}^{2}$ defined in (17.37) is unbiased for $\sigma _ {\varepsilon}^{2}$ under (17.18), (17.25) and (17.26).

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.25)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Read upper summation limit $N$ in place of printed $n$ in (17.37), and assume $T _ {i} \ge 1$ ($i = 1, \dots, N$), $n - N - k \gt 0$, $\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k$ ($\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$), and (17.18), (17.25), (17.26) holding conditional on the full-sample regressor matrix $𝑿$ with cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for all $i \ne j$ (plus $ℙ(\mathop{\mathrm{rank}}\nolimits(\dot{𝑿}) = k) = 1$ for unconditional unbiasedness).

**Note.** Asks for a proof of Result (17.12 unbiasedness of fixed effects error variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2423-2423; manuscript p. 651.
