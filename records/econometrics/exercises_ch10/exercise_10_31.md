[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.31

**Depends on:** Definition (10.30 pairs cluster bootstrap), Definition (10.18 accelerated bias-corrected percentile interval), Exercise 4.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.31** In Exercise 4.26 you extended the work from Duflo, Dupas, and Kremer (2011). Repeat that regression, now calculating the standard error by cluster bootstrap. Report a $\mathrm{BC} _ {a}$ confidence interval for each coefficient.

**Note (addendum).** Mathematical completion (problem hypotheses): Note that under clustered sampling with $G$ mutually independent school clusters, computing the $\mathrm{BC} _ a$ acceleration constant $\widehat{a}$ consistently requires **delete-cluster** leave-one-cluster-out estimates $\widehat{\beta} _ {(-g)}$ ($g = 1, \dots, G$, assuming $𝑿 _ {(-g)}'𝑿 _ {(-g)} \gt 0$ for each $g$) rather than observation-level delete-1 jackknife differences.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1918-1918; manuscript p. 305.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
