[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.21 Kenyan school tracking)

**Depends on:** none

**Statement.**
It might be easiest to understand the idea of clusters by considering a concrete example. Duflo, Dupas, and Kremer (2011) investigate the impact of tracking (assigning students based on initial test score) on educational attainment in a randomized experiment. An extract of their data set is available on the textbook webpage in the file `DDK2011`.

In 2005, 140 primary schools in Kenya received funding to hire an extra first grade teacher to reduce class sizes. In half of the schools (selected randomly) students were assigned to classrooms based on an initial test score ("tracking"); in the remaining schools the students were randomly assigned to classrooms. For their analysis the authors restricted attention to the 121 schools which initially had a single first-grade class.

The key $\text{regression}{ }^{4}$ in the paper is

$$
    \mathit{TestScore} _ {i g}=-0.071+0.138 \mathit{Tracking} _ {g}+e _ {i g} \qquad (4.46)
$$

where $\mathit{TestScore} _ {i g}$ is the standardized test score (normalized to have mean 0 and variance 1) of student $i$ in school $g$, and $\mathit{Tracking} _ {g}$ is a dummy equal to 1 if school $g$ was tracking. The OLS estimates indicate that schools which tracked the students had an overall increase in test scores by about 0.14 standard deviations, which is meaningful. More general versions of this regression are estimated, many of which take the form

$$
    \mathit{TestScore} _ {i g}=\alpha+\gamma \mathit{Tracking} _ {g}+X _ {i g}^{\prime} \beta+e _ {i g} \qquad (4.47)
$$

where $X _ {i g}$ is a set of controls specific to the student (including age, gender, and initial test score).

${ }^{4}$ Table 2, column (1). Duflo, Dupas and Kremer (2011) report a coefficient estimate of 0.139, perhaps due to a slightly different calculation to standardize the test score.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1348-1364, 1946-1946; manuscript p. 124.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
