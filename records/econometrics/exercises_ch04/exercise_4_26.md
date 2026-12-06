[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.26

**Depends on:** Definition (4.21 cluster-robust covariance estimator), Example (4.21 clustered school standard errors), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.26** Extend the empirical analysis reported in Section 4.21 using the `DDK2011` dataset on the textbook website.. Do a regression of standardized test score (*totalscore* normalized to have zero mean and variance 1) on tracking, age, gender, being assigned to the contract teacher, and student's percentile in the initial distribution. (The sample size will be smaller as some observations have missing variables.) Calculate standard errors using both the conventional robust formula, and clustering based on the school.

(a) Compare the two sets of standard errors. Which standard error changes the most by clustering? Which changes the least?

(b) How does the coefficient on *tracking* change by inclusion of the individual controls (in comparison to the results from (4.60))?

**Referenced equations:**

$$
    \begin{array}{rcccl}\mathit{TestScore} _ {i g}=- & 0.071 & + & 0.138 & \mathit{Tracking} _ {g}+e _ {i g}. \cr & (0.019) & & (0.026) & \cr & [0.054] & & [0.078] & \end{array} \qquad (4.60)
$$

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1932-1936; manuscript p. 137.
