[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.19

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Definition (15.27 structural VAR with long-run restrictions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.19** Take the quarterly series *gdpc1* (real GDP), *m1realx* (real M1 money stock), and *cpiaucsl* (CPI) from `FRED-QD`. Create nominal M1 (multiply *m1realx* times *cpiaucsl*), and transform real GDP and nominal M1 to growth rates. The hypothesis of monetary neutrality is that the nominal money supply has no effect on real outcomes such as GDP. Strict monetary neutrality states that there is no short or long-term effect. Long-run neutrality states that there is no long-term effect.

(a) To test strict neutrality use a Granger-causality test. Regress GDP growth on four lags of GDP growth and four lags of money growth. Test the hypothesis that the four money lags jointly have zero coeffficients. Use robust standard errors. Interpret the results.
(b) To test long-run neutrality test if the sum of the four coefficients on money growth equals zero. Interpret the results.
(c) Estimate a structural VAR in real GDP growth and nominal money growth imposing the long-run neutrality of money. Explain your method.
(d) Report estimates of the impulse responses of the levels of GDP and nominal money to the two shocks. Interpret the results.

**Referenced equations:**

$$
    𝑪=\left[\begin{array}{cc}
    c _ {11} & 0 \cr
    c _ {21} & c _ {22}
    \end{array}\right] . \qquad (15.24)
$$

$$
    𝑪 𝑪^{\prime}=𝑨(1)^{-1} 𝑩 𝑩^{\prime} 𝑨(1)^{-1 \prime}=𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime} . \qquad (15.25)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (c)-(d), assume the bivariate growth-rate $\mathop{\mathrm{VAR}}\nolimits(p)$ is causal and covariance stationary with ${\Sigma \gt 0}$ and $\det 𝑨(1) \ne 0$, order real GDP growth first and nominal money growth second to match the lower-triangular long-run neutrality matrix $𝑪$ in (15.24) with positive diagonal normalization $c _ {11} \gt 0, c _ {22} \gt 0$ (`Definition (15.27 structural VAR with long-run restrictions)`), and include the $\ell = 0$ impact term when cumulating growth-rate responses into log-level responses in part (d).

**Note.** Part (a) also uses the Granger non-causality test from Section 14.42. Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1353-1358; manuscript p. 548.
