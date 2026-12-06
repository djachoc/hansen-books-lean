[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

### Exercise 26.12

**Depends on:** Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE), Example (26.2 CPS marital status probabilities), Example (26.3 CPS marital status multinomial logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.12** Use the `cps09mar` dataset and the subset of men. Estimate a multinomial logit model for marriage status similar to Figure 26.1 as a function of *age*. How do your findings compare with those for women?

**Note (addendum).** Mathematical completion (problem hypotheses): To match Figure 26.1 (`Example (26.2 CPS marital status probabilities)` and `Example (26.3 CPS marital status multinomial logit)`), partition `marital` into the same $J = 4$ categories (married `marital` ${\in \lbrace1, 2, 3, 4\rbrace}$ including widowed, divorced, separated, and never married), restrict to the analogous education group (college-educated men), use a quadratic spline in `age` with a single knot at age ${40}$, and normalize one base alternative $\beta _ {J} = 0$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 809-809; manuscript p. 851.
