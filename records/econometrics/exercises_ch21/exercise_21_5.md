[Econometrics: records](../README.md) / [`exercises_ch21`](README.md)

### Exercise 21.5

**Depends on:** Example (21.2 Head Start application), Definition (21.8 simple rectangular-kernel RDD estimator), Example (21.8 Head Start simple RDD regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.5 Use the datafile LM2007 on the textbook webpage. Replicate the regresssion (21.5) using the subsample with poverty rates in the interval ${59.1984 \pm 13.8}$ (as described in the text). Repeat with intervals of ${59.1984 \pm 7}$ and ${59.1984 \pm 20}$. Report your estimates of the conditional ATE and standard error. The dependent variable is mort_age59_related_postHS. (The running variable is povrate60.)

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

$$
    \widehat{Y}=\underset{(9.13)}{-3.11}+\underset{(0.17)}{0.11} X+\underset{(0.23)}{0.18}(X-59.2) D-\underset{(1.06)}{2.20} D . \qquad (21.5)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Use exact cut-off centering $c = 59.1984$ in $D _ {i} = \mathbb{1}\lbrace X _ {i} \ge c\rbrace$ and $(X _ {i} - c)D _ {i}$ (whereas display (21.5) prints rounded ${59.2}$ and Section 21.8 misprints ${59.1984 \pm 13.8}$ as $[45.4, 72.0]$ instead of $[45.3984, 72.9984]$), drop observations with missing `mort_age59_related_postHS` or `povrate60`, and specify Eicker–Huber–White heteroskedasticity-robust standard errors.

**Note.** In Section 21.8 the interval ${59.1984 \pm 13.8}$ is printed as $[45.4, 72.0]$ (an arithmetic slip for $[45.4, 73.0]$). Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 365-365; manuscript p. 758.
