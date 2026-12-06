[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.9 pivotal distribution)

**Depends on:** Definition (5.9 t-ratio)

**Statement.**
This derivation shows that the t-ratio has a sampling distribution which depends only on the quantity $n-k$. The distribution does not depend on any other features of the data. In this context, we say that the distribution of the t-ratio is **pivotal**, meaning that it does not depend on unknowns.

**Note (addendum).** Mathematical completion: Formally, let $𝒫 = \lbrace P _ {\beta, \sigma^{2}, G _ {X}} : \beta \in ℝ^{k},\thinspace \sigma^{2} \in (0, \infty),\thinspace G _ {X} \in 𝒢 _ {k}\rbrace$ denote the semiparametric family of data-generating laws satisfying `Definition (5.5 normal regression model)` with $ℙ _ {G _ {X}}(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. A measurable function $T(𝒀, 𝑿; \beta _ {j})$ is **pivotal** over $𝒫$ if its pushforward distribution under $P _ {\beta, \sigma^{2}, G _ {X}}$ is a single fixed Borel probability measure on $ℝ$ (here $t _ {n-k}$) invariant to $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ and to the regressor distribution $G _ {X} \in 𝒢 _ {k}$.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 419-419; manuscript p. 147.
