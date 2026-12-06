[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.18

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Example (Section 20.30 Angrist and Lavy 1999)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.18** The AL1999 dataset is from Angrist and Lavy (1999). It contains 4067 observations on classroom test scores and explanatory variables including those described in Section 20.30. In Section 20.30 we report a nonparametric instrumental variables regression of reading test scores (avgverb) on classize, disadvantaged, enrollment, and a dummy for grade=4, using the Angrist-Levy variable (20.42) as an instrument. Repeat the analysis but instead of reading test scores use math test scores (avgmath) as the dependent variable. Comment on the similarities and differences with the results for reading test scores.

**Referenced equations:**

$$
    p=\frac{\text { enrollment }}{1+\lfloor 1-\text { enrollment/40 }\rfloor} \qquad (20.42)
$$

**Note (printed slip).** The referenced Maimonides-rule instrument (20.42) prints $p = \frac{\text{enrollment}}{1 + \lfloor 1 - \text{enrollment}/40 \rfloor}$, which divides by zero for $\text{enrollment} \in (40, 80]$ (integer enrollments ${41, \ldots, 80}$); read $p = \frac{\text{enrollment}}{1 + \lfloor (\text{enrollment} - 1)/40 \rfloor}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Use the corrected Maimonides-rule instrument $p = \frac{\text{enrollment}}{1 + \lfloor(\text{enrollment} - 1)/40\rfloor}$ in place of (20.42) (`Note (printed slip)`), cluster standard errors and Wald tests at the school level as in `Example (Section 20.30 Angrist and Lavy 1999)` (verifying full rank of $𝒁 _ {10}^{\prime}𝑿 _ {10}$ on the `avgmath` sample), and if computing the predicted 20-to-40 class-size impact $\theta$ at the sample mean of `disadvantaged/14`, use the interaction coefficient $\beta _ {7}$ rather than $\beta _ {4}$ ($\theta = \frac{1}{2}\beta _ {1} + \frac{3}{4}\beta _ {2} + \frac{7}{8}\beta _ {3} + \frac{1}{2}\overline{(\text{disadvantaged}/14)}\thinspace\beta _ {7}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1503-1503; manuscript p. 745.

**Note (references).** (1) Angrist, Joshua D. and Victor Lavy (1999): “Using Maimonides’ rule to estimate the effect of class size on scholastic achievement,” *Quarterly Journal of Economics*, 114, 533-575. · [DOI 10.1162/003355399556061](https://doi.org/10.1162/003355399556061)
