<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch01.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 2 entries (2 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (1.4 returns to schooling)

**Depends on:** none

**Statement.**
For example, a concern in labor economics is the returns to schooling – the change in earnings induced by increasing a worker’s education, holding other variables constant. Another issue of interest is the earnings gap between men and women.

Ideally, we would use **experimental** data to answer these questions. To measure the returns to schooling, an experiment might randomly divide children into groups, mandate different levels of education to the different groups, and then follow the children’s wage path after they mature and enter the labor force. The differences between the groups would be direct measurements of the effects of different levels of education. However, experiments such as this would be widely condemned as immoral! Consequently, in economics experimental data sets are typically narrow in scope.

Instead, most economic data is **observational**. To continue the above example, through data collection we can record the level of a person’s education and their wage. With such data we can measure the joint distribution of these variables and assess their joint dependence. But from observational data it is difficult to infer **causality** as we are not able to manipulate one variable to see the direct effect on the other. For example, a person’s level of education is (at least partially) determined by that person’s choices. These factors are likely to be affected by their personal abilities and attitudes towards work. The fact that a person is highly educated suggests a high level of ability, which suggests a high relative wage. This is an alternative explanation for an observed positive correlation between educational levels and wages. High ability individuals do better in school, and therefore choose to attain higher levels of education, and their high ability is the fundamental reason for their high wages. The point is that multiple explanations are consistent with a positive correlation between schooling levels and education. Knowledge of the joint distribution alone may not be able to distinguish between these explanations.

> Most economic data sets are observational, not experimental. This means that all variables must be treated as random and possibly jointly determined.

This discussion means that it is difficult to infer causality from observational data alone. Causal inference requires identification, and this is based on strong assumptions.

**Note (printed slip).** Printed: “multiple explanations are consistent with a positive correlation between schooling levels and education”. Read “between schooling levels and wages”: the correlation being explained is the one named two sentences earlier, “an observed positive correlation between educational levels and wages”.

**Note (addendum).** Mathematical completion: In the Neyman-Rubin potential-outcomes framework (`Causalean`; Savje, Aronow, and Hudgens (2021)), let $\mathcal{S} \subseteq \mathbb{R}$ denote schooling levels and let $\{Y_{i}(s) : s \in \mathcal{S}\}$ be measurable potential earnings on $(\Omega, \mathcal{F}, \mathbb{P})$ under the Stable Unit Treatment Value Assumption (no cross-unit interference and consistency $Y_{i} = Y_{i}(S_{i})$ for realized schooling $S_{i}$; when returns are modeled in log wages $\log Y_{i}(s)$ as a proportional semi-elasticity $\frac{\partial}{\partial s}\log Y_{i}(s) = Y_{i}(s)^{-1}\frac{\partial}{\partial s}Y_{i}(s)$, strict positivity $Y_{i}(s) > 0$ $\mathbb{P}$-a.s. and $\mathbb{E}|\log Y_{i}(s)| < \infty$ are also required). For any $s' > s$ in $\mathcal{S}$ with $\mathbb{E}|Y(s)| < \infty$, $\mathbb{E}|Y(s')| < \infty$, and positive treatment probabilities $\mathbb{P}[S = s'] > 0, \mathbb{P}[S = s] > 0$, consistency yields the exact decomposition $\mathbb{E}[Y \mid S = s'] - \mathbb{E}[Y \mid S = s] = \mathbb{E}[Y(s') - Y(s) \mid S = s'] + (\mathbb{E}[Y(s) \mid S = s'] - \mathbb{E}[Y(s) \mid S = s])$. Under experimental random assignment $S \perp (Y(s), Y(s'))$ (with full compliance), conditioning on $S$ drops out so the selection-bias term $\mathbb{E}[Y(s) \mid S = s'] - \mathbb{E}[Y(s) \mid S = s]$ vanishes and $\mathbb{E}[Y \mid S = s'] - \mathbb{E}[Y \mid S = s] = \mathbb{E}[Y(s') - Y(s)]$ point-identifies the average causal effect. To prove rigorously that the observational joint law $P_{Y, S}$ alone cannot identify causal effects under ability confounding, let $(S, U) \sim \mathrm{N}(0, \boldsymbol{I}_{2})$ and fix $\gamma > 0$: under Model 1 ($Y(s) = \gamma s + U$ for all $s \in \mathbb{R}$), realized earnings are $Y = Y(S) = \gamma S + U$ and the causal effect is $\mathbb{E}[Y(s') - Y(s)] = \gamma(s' - s) > 0$; under Model 2, let unobserved ability be $A := \gamma S + U$ ($\operatorname{cov}(A, S) = \gamma > 0$) and set $Y(s) := A$ for all $s \in \mathbb{R}$, so realized earnings are again $Y = Y(S) = \gamma S + U$ while the causal effect is $\mathbb{E}[Y(s') - Y(s)] = 0$. Both models induce the *identical* observable random pair $(Y, S)$ and bivariate normal law $P_{Y, S}$ with $\operatorname{cov}(Y, S) = \gamma > 0$, proving non-identification without further identifying restrictions.

**Note.** Section 1.4 Observational Data. Source passage: Ch_01/Ch_01.md, lines 66-74; manuscript p. 3-4.

**Note (references).** (1) Sävje, F., Aronow, P. M. and Hudgens, M. G. (2021). "Average treatment effects in the presence of unknown interference." The Annals of Statistics 49(2), 673-701. · [DOI 10.1214/20-AOS1973](https://doi.org/10.1214/20-AOS1973)

---

### Example (1.8 CPS wage data files)

**Depends on:** Definition (1.3 data and sample)

**Statement.**
For example, the text makes frequent reference to a wage data set extracted from the Current Population Survey. This data set is named `cps09mar`, and is represented by the files `cps09mar_description.pdf`, `cps09mar.xlsx`, `cps09mar.txt`, and `cps09mar.dta`.

**Note.** Section 1.8 Data Files for Textbook. Source passage: Ch_01/Ch_01.md, lines 163-163; manuscript p. 8.
