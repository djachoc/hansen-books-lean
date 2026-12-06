[Econometrics: records](../README.md) / [`ch21`](README.md)

### Result (21.7 identification in partially linear RDD with covariates)

**Depends on:** Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.7 partially linear RDD model with covariates), Theorem 21.1

**Regime.** sharp RDD assignment D = 1{X >= c}; partially linear potential outcome CEFs with m_0(x) and m_1(x) continuous at x = c (inherited: Theorem 21.1, Definition (21.7 partially linear RDD model with covariates))

**Delivers.** identification of the cut-off conditional ATE as m(c+, z) - m(c-, z)

**Statement.**
A minor extension of Theorem 21.1 shows that the conditional ATE is $\bar{\theta}=m(c+, z)-m(c-, z)$.

**Proof.** Not proved in source. Stated as a minor extension of Theorem 21.1.

**Note (addendum).** Mathematical completion (omitted proof of covariate-adjusted sharp RD identification): Assume $D = \mathbb{1}\lbrace X \ge c\rbrace$, $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, $\Vert Z\Vert \in L^{1}(ℙ)$, continuity of $m _ {0}$ and $m _ {1}$ at $x = c$, and two-sided conditional support positivity of $X$ given $Z = z$ around $c$ for $P _ {Z}$-a.e. $z$ (e.g., conditional density $f _ {X \mid Z}(x \mid z) \gt 0$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0}){}$). Because $\mathbb{1}\lbrace X \lt c\rbrace$ and $\mathbb{1}\lbrace X \ge c\rbrace$ are $\sigma(X, Z)$-measurable, `Theorem 2.3` applied to $Y = Y _ {0}\mathbb{1}\lbrace X \lt c\rbrace + Y _ {1}\mathbb{1}\lbrace X \ge c\rbrace$ yields $𝔼[Y \mid X, Z] = \mathbb{1}\lbrace X \lt c\rbrace 𝔼[Y _ {0} \mid X, Z] + \mathbb{1}\lbrace X \ge c\rbrace 𝔼[Y _ {1} \mid X, Z] = m _ {0}(X)\mathbb{1}\lbrace X \lt c\rbrace + m _ {1}(X)\mathbb{1}\lbrace X \ge c\rbrace + \beta^{\prime}Z$ $ℙ$-a.s. Fixing $z$ in this support set and taking one-sided limits as $x \downarrow c$ and $x \uparrow c$ gives $m(c+, z) = \lim _ {x \downarrow c}(m _ {1}(x) + \beta^{\prime}z) = m _ {1}(c) + \beta^{\prime}z$ and $m(c-, z) = \lim _ {x \uparrow c}(m _ {0}(x) + \beta^{\prime}z) = m _ {0}(c) + \beta^{\prime}z$, so $m(c+, z) - m(c-, z) = m _ {1}(c) - m _ {0}(c) = 𝔼[Y _ {1} - Y _ {0} \mid X = c, Z = z]$ (independent of $z$). Integrating over $Z \mid X = c$ by the Law of Iterated Expectations (`Theorem 2.2`) gives $\bar{\theta} = 𝔼[𝔼[Y _ {1} - Y _ {0} \mid X = c, Z] \mid X = c] = m _ {1}(c) - m _ {0}(c) = m(c+, z) - m(c-, z)$. More generally, even if covariate slopes differ across arms ($𝔼[Y _ {d} \mid X = x, Z = z] = m _ {d}(x) + \beta _ {d}^{\prime}z$) or the partially linear specification is misspecified, local linear additive covariate adjustment remains consistent for $\bar{\theta}$ whenever $𝔼[Z \mid X = x]$ is continuous at $x = c$ (Calonico, Cattaneo, Farrell, and Titiunik (2019, Theorem 1)).

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 218-218; manuscript p. 753.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, Max H. Farrell, and Rocío Titiunik (2019): “Regression discontinuity designs using covariates,” *Review of Economics and Statistics*, 101, 442-451. · [DOI 10.1162/rest_a_00760](https://doi.org/10.1162/rest_a_00760)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L153-L184). Also: [`result_21_7_identification_partially_linear_rdd`](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L112-L151)
