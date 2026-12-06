[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.1 resampling)

**Depends on:** none

**Statement.**
In this chapter we introduce a set of alternative inference methods which are based around the concept of resampling - which means using sampling information extracted from the empirical distribution of the data.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ carrying the observed sample $𝒳 _ n = (Y _ 1, \dots, Y _ n)$ valued in a measurable space $(𝒴^n, ℬ(𝒴)^{\otimes n})$, a resampling method augments $(\Omega, ℱ, ℙ)$ with an independent auxiliary probability space $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$ (or a deterministic finite index family in the jackknife) and constructs pseudo-samples $𝒳 _ n^\ast(\omega, \omega^\ast)$ measurable with respect to $ℱ \otimes ℱ^\ast$; deterministic subset-deletion schemes (jackknife) require no auxiliary randomness, whereas randomized resampling schemes (bootstrap) induce a regular conditional distribution $ℒ(\widehat{\theta}^\ast \mid 𝒳 _ n = 𝐲)$ approximated numerically via $B$ conditionally i.i.d. draws on $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 9-9; manuscript p. 257.
