[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.8 Stata commands for within transformation)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
It is not typically needed to directly program the within transformation, but if it is desired the following Stata commands easily do so.

**Stata Commands for Within Transformation**

```stata
* x is the original variable
* id is the group identifier
* xdot is the within-transformed variable
egen xmean = mean(x), by(id)
gen xdot = x - xmean
```

**Note (addendum).** Mathematical completion: In unbalanced panels or models with lagged variables, `egen xmean = mean(x), by(id)` averages `x` across *all* rows where `x` is non-missing, including rows where the dependent variable `y` or other regressors in the model are missing (such as ${1970}$ and ${1987}$ in Table 17.1). To reproduce the exact within transformation $\dot{𝑿} _ {i} = 𝑴 _ {i}𝑿 _ {i}$ on the complete-case estimation sample $S _ {i}$ (Section 17.21; Wooldridge (2019, Section 2.1)), `egen` must be restricted via an `if !missing(y, x1, ..., xk)` qualifier (and a subsequent `regress ydot xdot, nocons` still undercounts classical degrees of freedom by $N$ unless `xtreg, fe` or `areg` is used; Section 17.13).

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 465-475; manuscript p. 611.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)
