[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.11 criterion-based statistic)

**Depends on:** Definition 9.1, Definition 9.2

**Statement.**
Criterion-based testing applies when we have a criterion function, say $J(\beta)$ with $\beta \in B$, which is minimized for estimation, and the goal is to test $ℍ _ {0}: \beta \in B _ {0}$ versus $ℍ _ {1}: \beta \notin B _ {0}$ where $B _ {0} \subset \beta$. Minimizing the criterion function over $B$ and $B _ {0}$ we obtain the unrestricted and restricted estimators

$$
    \begin{aligned}
    & \widehat{\beta}=\underset{\beta \in B}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) \cr
    & \widetilde{\beta}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
    \end{aligned}
$$

The **criterion-based statistic** for $ℍ _ {0}$ versus $ℍ _ {1}$ is proportional to

$$
    J=\min _ {\beta \in B _ {0}} J(\beta)-\min _ {\beta \in B} J(\beta)=J(\widetilde{\beta})-J(\widehat{\beta}) .
$$

The criterion-based statistic $J$ is sometimes called a **distance** statistic, a **minimum-distance** statistic, or a **likelihood-ratio-like** statistic.

Since $B _ {0}$ is a subset of $B, J(\widetilde{\beta}) \geq J(\widehat{\beta})$ and thus $J \geq 0$. The statistic $J$ measures the cost on the criterion of imposing the null restriction $\beta \in B _ {0}$.

**Note (printed slip).** The text writes “where B₀ ⊂ β”; read B₀ ⊂ B, the null set being a subset of the parameter space B, as in “Since B₀ is a subset of B” a few lines later.

**Note (addendum).** Mathematical completion: Even when $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B} J(\beta)$ or $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B _ {0}} J(\beta)$ is non-unique or unattained, the criterion-based discrepancy $J := \inf _ {\beta \in B _ {0}} J(\beta) - \inf _ {\beta \in B} J(\beta) \in [0, \infty]$ is uniquely defined whenever $\emptyset \neq B _ {0} \subseteq B$ and $\inf _ {\beta \in B} J(\beta) \in ℝ$; attainment by measurable minimizers $\widehat{\beta} \in B$ and $\widetilde{\beta} \in B _ {0}$ is guaranteed via Weierstrass's theorem and measurable selection (Jennrich (1969, Lemma 2)) when $B _ {0} \subseteq B \subseteq ℝ^{k}$ are nonempty closed sets and $\beta \mapsto J(\beta)$ is continuous and coercive ($J(\beta) \to +\infty$ as $\Vert\beta\Vert \to \infty$).

**Note.** Section 9.11 Criterion-Based Tests. Source passage: Ch_09/Ch_09.md, lines 328-345; manuscript p. 232.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
