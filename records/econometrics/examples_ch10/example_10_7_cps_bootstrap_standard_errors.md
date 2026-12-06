[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.7 CPS bootstrap standard errors)

**Depends on:** Example (Section 10.2 CPS wage regression), Example (Section 10.4 jackknife standard errors), Definition (10.7 bootstrap standard error)

**Statement.**
In Table 10.2 we report the four parameter estimates introduced in Section 10.2 along with asymptotic, jackknife and bootstrap standard errors. We also report four bootstrap confidence intervals which will be introduced in subsequent sections.

For these four estimators we can see that the bootstrap standard errors are quite similar to the asymptotic and jackknife standard errors. The most noticable difference arises for $\widehat{\beta} _ {2}$, where the bootstrap standard error is about 10\% larger than the asymptotic standard error.

Table 10.2: Comparison of Methods
| &nbsp; | $\widehat{\beta} _ {1}$ | $\widehat{\beta} _ {2}$ | $\widehat{\sigma}^{2}$ | $\widehat{\mu}$ |
| :--- | :--- | :--- | :--- | :--- |
| Estimate | 0.155 | 0.698 | 0.144 | 25.80 |
| Asymptotic s.e. | (0.031) | (0.493) | (0.043) | (2.29) |
| Jackknife s.e. | (0.032) | (0.514) | (0.046) | (2.39) |
| Bootstrap s.e. | (0.034) | (0.548) | (0.041) | (2.38) |
| 95\% Percentile Interval | [0.08, 0.21] | [-0.27, 1.91] | [0.06, 0.22] | [21.4, 30.7] |
| 95\% BC Percentile Interval | [0.08, 0.21] | [-0.25, 1.93] | [0.09, 0.28] | [22.0, 31.5] |
| $95 {\char"25} \mathrm{BC} _ {a}$ Percentile Interval | [0.08, 0.21] | [-0.25, 1.93] | [0.09, 0.28] | [22.0, 31.5] |
| 95\% Percentile-t Interval | [0.09, 0.21] | [-0.20, 1.81] | [0.08, 0.34] | [21.6, 32.2] |

In Stata, bootstrap standard errors for coefficient estimates in many models are obtained by the `vce(bootstrap, reps(#))` option, where `#` is the number of bootstrap replications. For nonlinear functions of the coefficients or other estimators the `bootstrap` command can be combined with any other command to obtain bootstrap standard errors. Synonyms for `bootstrap` are `bstrap` and `bs`.

To illustrate, below we list the Stata commands which will calculate ${ }^{1}$ the bootstrap standard errors listed above.

**Stata Commands**

```stata
reg wage education if mbf12 == 1, vce(bootstrap, reps(10000))
bs (e(rss)/e(N)), reps(10000): reg wage education if mbf12 == 1
bs (exp(16*_b[education]+_b[_cons]+e(rss)/e(N)/2)), reps(10000): ///
    reg wage education if mbf12 == 1
```

${ }^{1}$ They will not *precisely* replicate the standard errors since those in Table 10.2 were produced in Matlab which uses a different random number sequence.

**Note.** The footnote attached to the Stata illustration is in the closing Notes section, working-copy line 1922. Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 349-376, 1922-1922; manuscript p. 266-267.
