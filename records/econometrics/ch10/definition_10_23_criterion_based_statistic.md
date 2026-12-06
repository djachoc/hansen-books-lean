[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.23 criterion-based statistic)

**Depends on:** none

**Statement.**
A criterion-based estimator takes the form

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J(\beta)
$$

for some criterion function $J(\beta)$. This includes least squares, maximum likelihood, and minimum distance. Given a hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ where $\theta=r(\beta)$, the restricted estimator which satisfies $ℍ _ {0}$ is

$$
    \widetilde{\beta}=\underset{r(\beta)=\theta _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

A criterion-based statistic to test $ℍ _ {0}$ is

$$
    J=\min _ {r(\beta)=\theta _ {0}} J(\beta)-\min _ {\beta} J(\beta)=J(\widetilde{\beta})-J(\widehat{\beta}) .
$$

A criterion-based test rejects $ℍ _ {0}$ for large values of $J$. A bootstrap test uses the bootstrap algorithm to calculate the critical value.

**Note (addendum).** Mathematical completion: Existence and measurability of $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℬ} J(\beta)$ and $\widetilde{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℬ,\thinspace r(\beta) = \theta _ 0} J(\beta)$ hold when $ℬ \subset ℝ^k$ is compact, $\lbrace \beta \in ℬ : r(\beta) = \theta _ 0 \rbrace$ is nonempty ($r$ continuous), and $\beta \mapsto J(\beta)$ is a Carathéodory integrand (Jennrich (1969, Lemma 2)), guaranteeing $J = J(\widetilde{\beta}) - J(\widehat{\beta}) \ge 0$ deterministically by set inclusion $\lbrace\beta \in ℬ : r(\beta) = \theta _ 0\rbrace \subset ℬ$.

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1288-1306; manuscript p. 289.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
