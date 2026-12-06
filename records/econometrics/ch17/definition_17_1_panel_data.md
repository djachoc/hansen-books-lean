[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.1 panel data)

**Depends on:** none

**Statement.**
Economists traditionally use the term **panel data** to refer to data structures consisting of observations on individuals for multiple time periods. Other fields such as statistics typically call this structure **longitudinal data**. The observed "individuals" can be, for example, people, households, workers, firms, schools, production plants, industries, regions, states, or countries. The distinguishing feature relative to cross-sectional data sets is the presence of multiple observations for each individual. More broadly, panel data methods can be applied to any context with cluster-type dependence.

**Note (addendum).** Mathematical completion: Formally, on a probability space $(\Omega, ℱ, ℙ)$, a panel (longitudinal) sample is an indexed family of random elements $\lbrace W _ {it} : i \in \lbrace1, \dots, N\rbrace,\thinspace t \in S _ {i}\rbrace$ partitioning the $n = \sum _ {i=1}^{N} \vert S _ {i}\vert$ observations into $N$ individual clusters $𝑾 _ {i} := (W _ {it}) _ {t \in S _ {i}}$ (`Definition (4.21 cluster indexing and notation)`). Micro-panel asymptotic theory in this chapter maintains mutual independence of $\lbrace 𝑾 _ {1}, \dots, 𝑾 _ {N}\rbrace$ across individuals $i$ as $N \to \infty$ while leaving temporal dependence across $t \in S _ {i}$ within each cluster $𝑾 _ {i}$ unrestricted (Hansen and Lee (2019, Section 2)); in macro panels where common aggregate shocks induce cross-unit dependence across $i$, one-way individual clustering is invalid unless common shocks are absorbed by time effects (Section 17.27) or spatial/time-series HAC methods (such as Driscoll and Kraay (1998)) are used.

**Note.** Section 17.1 Introduction. Source passage: Ch_17/Ch_17.md, lines 7-7; manuscript p. 601.

**Note (references).** (1) Driscoll, John C. and Aart C. Kraay (1998): “Consistent covariance matrix estimation with spatially dependent panel data,” *The Review of Economics and Statistics*, 80, 549-560. · [DOI 10.1162/003465398557825](https://doi.org/10.1162/003465398557825) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
