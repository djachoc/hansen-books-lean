[Econometrics: records](../README.md) / [`exercises_ch19`](README.md)

### Exercise 19.11

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.11** We will consider a nonlinear AR(1) model for gdp growth rates

$$
    \begin{aligned}
    & Y _ {t}=m\left(Y _ {t-1}\right)+e _ {t} \cr
    & Y _ {t}=100\left(\left(\frac{\mathit{GDP} _ {t}}{\mathit{GDP} _ {t-1}}\right)^{4}-1\right)
    \end{aligned}
$$

(a) Create GDP growth rates $Y _ {t}$. Extract the level of real U.S. GDP (*gdpc1*) from `FRED-QD` and make the above transformation to growth rates.
(b) Use Nadaraya-Watson to estimate $m(x)$. Plot with $95 {\char"25}$ confidence intervals.
(c) Repeat using the Local Linear estimator.
(d) Do you see evidence of nonlinearity?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of the growth-rate transformation requires $\mathit{GDP} _ {t-1} \gt 0$ for all $t \ge 1$. Furthermore, because $\lbrace(Y _ {t}, Y _ {t-1})\rbrace$ is a dependent autoregression rather than an i.i.d. sample, asymptotic validity of the pointwise Nadaraya–Watson and local linear estimators and the standard-error/confidence-interval formulas (19.18)–(19.20) in parts (b)–(c) requires $\lbrace Y _ {t}\rbrace$ to be strictly stationary and strongly mixing ($\alpha$-mixing) with stationary density $f _ {Y}(x) \gt 0$, together with the martingale-difference error condition $𝔼[e _ {t} \mid Y _ {t-1}, Y _ {t-2}, \dots] = 0$ and $𝔼[e _ {t}^{2} \mid Y _ {t-1}, Y _ {t-2}, \dots] = \sigma^{2}(Y _ {t-1})$ (under which local kernel weighting asymptotically decorrelates lags without requiring HAC terms; Robinson (1983); Fan and Yao (2003)).

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1241-1253; manuscript p. 705-706.

**Note (references).** (1) Fan, Jianqing and Qiwei Yao (2003): *Nonlinear Time Series: Nonparametric and Parametric Methods*, Springer-Verlag. · [DOI 10.1007/978-0-387-69395-8](https://doi.org/10.1007/978-0-387-69395-8) (2) Robinson, Peter M. (1983): “Nonparametric estimators for time series,” *Journal of Time Series Analysis*, 4, 185-207. · [DOI 10.1111/j.1467-9892.1983.tb00368.x](https://doi.org/10.1111/j.1467-9892.1983.tb00368.x)
