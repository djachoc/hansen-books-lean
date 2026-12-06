[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.17

**Depends on:** Definition (25.2 response probability), Definition (25.3 probit model), Definition (25.3 linear series model), Definition (25.3 index series model), Example (25.2 marriage probability given age)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.17** Use the cps09mar dataset and the subset of women with a college degree. Set $Y=1$ if marital equals 1, 2, or 3, and set $Y=0$ otherwise. Estimate a binary choice model for $Y$ as a possibly nonlinear function of age. Describe the motivation for the model you use. Plot the estimated response probability. How do the estimates compare with those for men from Figure 25.1?

**Note (addendum).** Mathematical completion (problem hypotheses): Note when comparing estimates with Figure 25.1 that Footnote 1 of Section 25.2 defines $Y = 1$ for Figure 25.1 using `marital` ${\in \lbrace1, 2, 3, 4\rbrace}$ (including widowed individuals `marital == 4`), whereas this exercise specifies `marital` ${\in \lbrace1, 2, 3\rbrace}$ (excluding widowed individuals, which alters empirical probabilities at older ages); assume also that the chosen age basis has full column rank on the college-educated female subsample without complete or quasi-complete separation.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 813-813; manuscript p. 828.
