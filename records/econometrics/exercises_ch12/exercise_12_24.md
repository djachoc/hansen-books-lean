[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.24

**Depends on:** Example (Section 12.6 College Proximity), Example (12.9 Card college proximity IV and reduced form estimates), Definition (12.12 two-stage least squares estimator), Example (12.12 Card college proximity 2SLS estimates), Definition (12.13 limited information maximum likelihood estimator), Theorem 12.14, Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.24** You will replicate and extend the work reported in the chapter relating to Card (1995). The data is from the author's website and is posted as `Card1995`. The model we focus on is labeled 2SLS(a) in Table 12.1 which uses *public* and *private* as instruments for *edu*. The variables you will need for this exercise include *lwage76*, *ed76*, *age76*, *smsa76r*, *reg76r*, *nearc2*, *nearc4*, *nearc4a*, *nearc4b*. See the description file for definitions. Experience is not in the dataset, so needs to be generated as *age*$-$*edu*$-\text{6}$.

(a) First, replicate the reduced form regression presented in the final column of Table 12.2, and the 2SLS regression described above (using *public* and *private* as instruments for *edu*) to verify that you have the same variable defintions.
(b) Try a different reduced form model. The variable *nearc2* means "grew up near a 2-year college". See if adding it to the reduced form equation is useful.
(c) Try more interactions in the reduced form. Create the interactions _nearc4a*age76_ and $\textit{nearc4a{\char"2A}age76}{}^{2}/100$, and add them to the reduced form equation. Estimate this by least squares. Interpret the coefficients on the two new variables.
(d) Estimate the structural equation by 2SLS using the expanded instrument set \{_nearc4a_, _nearc4b_, _nearc4a*age76_, $\textit{nearc4a{\char"2A}age76}{}^{2} / 100$\}.
What is the impact on the structural estimate of the return to schooling?
(e) Using the Stock-Yogo test are the instruments strong or weak?
(f) Test the hypothesis that *edu* is exogenous for the structural return to schooling.
(g) Re-estimate the last equation by LIML. Do the results change meaningfully?

**Note (addendum).** Mathematical completion (problem hypotheses): To match the sample and variable definitions of `Table 12.1` and `Table 12.2` (`Example (Section 12.42 Programming)`), drop observations with missing `lwage76` (leaving $n = 3{,}010$), include `black` alongside `exp`, `exp2` (`= exp^2 / 100`), `reg76r` (`south`), `smsa76r` (`urban`), and an intercept as included exogenous regressors, and map `public` = `nearc4a` and `private` = `nearc4b`.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3644-3653; manuscript p. 412.

**Note (references).** (1) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
