[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.7

**Depends on:** Example (Section 18.5 Do Police Reduce Crime)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.7 Use the datafile DS2004 on the textbook webpage. The authors argued that an exogenous police presence would deter automobile theft. The evidence presented in the chapter showed that car theft was reduced for city blocks which received police protection. Does this deterrence effect extend beyond the same block? The dataset has the dummy variable *oneblock* which indicates if the city block is one block away from a protected institution.

(a) Calculate an analog of Table 18.3 which shows the difference between city blocks which are one block away from a protected institution and those which are more than one block away from a protected institution.
(b) Estimate a regression with block and month fixed effects which includes two treatment variables: for city blocks which are on the same block as a protected institution, and for city blocks which are one block away, both interacted with a post-July dummy. Exclude observations for July.

(c) Comment on your findings. Does the deterrence effect extend beyond the same city block?

**Note (addendum).** Mathematical completion (problem hypotheses): To ensure part (a) matches Table 18.3 (footnote 4) and the two-treatment fixed-effects specification in part (b), exclude July observations in part (a) as well and define the "more than one block away" control sample as blocks strictly more than one block from a protected institution (excluding both `oneblock == 1` and the ${37}$ zero-distance same-block units so the three distance categories partition the ${876}$ blocks); for inference in parts (b)–(c), cluster standard errors at the city-block level (Hansen and Lee (2019, Theorem 9)).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 404-409; manuscript p. 668-669.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
