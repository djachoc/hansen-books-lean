[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.29

**Depends on:** Definition (9.9 Wald statistic), Definition (9.14 F statistic), Definition (9.7 asymptotic p-value), Example (Section 4.19 Empirical Example)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.29** Using the `cps09mar` dataset and the subsample of non-Hispanic Black individuals (race code = 2) and white individuals (race code = 1) test the hypothesis that the returns to education is common across groups.

(a) Allow the return to education to vary across the four groups (white male, white female, Black male, Black female) by interacting dummy variables with education. Estimate an appropriate version of the regression reported in Table 4.1.

(b) Find the Wald (or F) statistic for this hypothessis. What is the appropriate distribution for the test statistic? Calculate the p-value of the test.

(c) What do you conclude?

**Note (printed slip).** Part (a) refers to “the regression reported in Table 4.1”; the wage regression is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (problem hypotheses): Parameterize the four group-specific education slopes (either four mutually exclusive group $\times$ $\mathit{education}$ terms omitting main $\mathit{education}$, or main $\mathit{education}$ plus three group $\times$ $\mathit{education}$ interactions) to avoid strict multicollinearity (`Definition (4.20 strict multicollinearity)`), and assume `Assumption 7.2` and `Assumption 7.4` hold on the combined $\mathit{race} \in \lbrace1, 2\rbrace$ subsample.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1321-1327; manuscript p. 256.
