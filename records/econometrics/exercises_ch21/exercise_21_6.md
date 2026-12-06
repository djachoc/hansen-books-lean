[Econometrics: records](../README.md) / [`exercises_ch21`](README.md)

### Exercise 21.6

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Example (21.5 Head Start baseline RDD estimate)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.6 Use the datafile LM2007 on the textbook webpage. Replicate the baseline RDD estimate as reported in Table 21.1. This uses a normalized Triangular kernel with a bandwidth of $h=8$. (If you use an unnormalized Triangular kernel (as used, for example, in Stata) this corresponds to a bandwidth of $h=19.6$ ). Repeat with a bandwidth of $h=4$ and $h=12$ (or $h=9.8$ and $h=29.4$ if an unnormalized Triangular kernel is used). Report your estimates of the conditional ATE and standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Under exact unit-variance rescaling (`Definition (19.3 common normalized second-order kernels)`), normalized Triangular bandwidths $h \in \lbrace4, 8, 12\rbrace$ correspond to $[-1, 1]$ Triangular bandwidths $h _ {0} = \sqrt{6}\thinspace h \in \lbrace4\sqrt{6}, 8\sqrt{6}, 12\sqrt{6}\rbrace \approx \lbrace9.798, 19.596, 29.394\rbrace$ (rounded to ${\lbrace9.8, 19.6, 29.4\rbrace}$), with standard errors defined via one-sided leave-one-out prediction errors $\widetilde{e} _ {i}$ in `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)` after dropping observations with missing outcome or running variable.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 367-367; manuscript p. 758.
