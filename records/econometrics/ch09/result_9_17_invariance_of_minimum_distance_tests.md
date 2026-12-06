[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.17 invariance of minimum distance tests)

**Depends on:** Definition (9.12 minimum distance statistic), Example (9.17 powers of the mean), Example (9.17 ratio of coefficients)

**Regime.** deterministic comparison of algebraic formulations of the same restriction in minimum distance testing

**Delivers.** Invariance to algebraic reformulation of the null restriction.

**Statement.**
A simple solution is to use the minimum distance statistic $J$ which equals $W$ with $r=1$ in the first example, and $\left\vert T _ {2}\right\vert$ in the second example. The minimum distance statistic is invariant to the algebraic formulation of the null hypothesis so is immune to this problem. Whenever possible, the Wald statistic should not be used to test nonlinear hypotheses.

**Proof.** Not proved in source.

**Note (printed slip).** The text says the minimum distance statistic “equals W with r = 1 in the first example”; the first example indexes the hypothesis by s, so read s = 1 (the statistic W₁).

**Note (printed slip).** The text says the minimum distance statistic equals “&#124;T₂&#124; in the second example”; with one linear restriction it equals the Wald statistic T₂², which gives the same test as &#124;T₂&#124; (T₂² > 3.84 exactly when &#124;T₂&#124; > 1.96).

**Note (addendum).** Mathematical completion (omitted proof of reparameterization invariance and exact calculation on the Section 9.17 examples): (1) *General invariance proof*: Let $r _ {1} : B \to ℝ^{q _ {1}}$ and $r _ {2} : B \to ℝ^{q _ {2}}$ be any two (possibly nonlinear and even differently dimensioned) constraint mappings that specify the **identical null subset** $B _ {0} = \lbrace\beta \in B : r _ {1}(\beta) = \theta _ {1,0}\rbrace = \lbrace\beta \in B : r _ {2}(\beta) = \theta _ {2,0}\rbrace \subseteq B$. Because the minimum distance criterion $J(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta)$ in (9.8) depends on $ℍ _ {0}$ exclusively through the feasible set $B _ {0}$ and never differentiates $r _ {1}$ or $r _ {2}$, $\inf _ {\beta \in B : r _ {1}(\beta) = \theta _ {1,0}} J(\beta) = \inf _ {\beta \in B _ {0}} J(\beta) = \inf _ {\beta \in B : r _ {2}(\beta) = \theta _ {2,0}} J(\beta)$ holds identically for every dataset and every weight matrix $\widehat{𝑾}$ (the same set-only invariance holds for $J^{0}$ and $F$; Dagenais and Dufour (1991)). (2) *Verification on the two Section 9.17 examples*: In `Example (9.17 powers of the mean)` ($\widehat{\sigma}^{2} \gt 0$), for any odd integer $s \ge 1$ on $B = ℝ$—or for *any* integer $s \ge 1$ on the positive domain $B = (0, \infty)$—we have $B _ {0} = \lbrace\beta \in B : \beta^{s} = 1\rbrace = \lbrace1\rbrace$, so $\widetilde{\beta} _ {\mathrm{emd}} = 1$ and $J^{\ast} = n(\widehat{\beta} - 1)^{2}/\widehat{\sigma}^{2} = W _ {1}$ identically (note a subtle algebraic caveat for *even* $s$ on $B = ℝ$: $\lbrace\beta \in ℝ : \beta^{s} = 1\rbrace = \lbrace-1, 1\rbrace$ strictly enlarges ${\lbrace1\rbrace}$, giving $J^{\ast} = n\min((\widehat{\beta} - 1)^{2}, (\widehat{\beta} + 1)^{2})/\widehat{\sigma}^{2}$, which equals $W _ {1}$ iff $\widehat{\beta} \ge 0$, an event of probability $1 - \Phi(-\sqrt{n}/\sigma) \to 1$ under $\beta = 1$). In `Example (9.17 ratio of coefficients)` ($\widehat{𝑽} _ {\widehat{\beta}} \gt 0$), on the domain $B = \lbrace\beta \in ℝ^{3} : \beta _ {2} \neq 0\rbrace$ where $\beta _ {1}/\beta _ {2}$ is defined, $B _ {0} = \lbrace\beta \in B : \beta _ {1}/\beta _ {2} = \theta _ {0}\rbrace = \lbrace\beta \in B : \beta _ {1} - \theta _ {0}\beta _ {2} = 0\rbrace$ is dense in the closed hyperplane $\overline{B} _ {0} = \lbrace\beta \in ℝ^{3} : 𝑹 _ {2}^{\prime}\beta = 0\rbrace$; by continuity of $\beta \mapsto J^{\ast}(\beta)$ and `Result (9.12 linear minimum distance and Wald equality)`, $\inf _ {\beta \in B _ {0}} J^{\ast}(\beta) = \min _ {\beta \in \overline{B} _ {0}} J^{\ast}(\beta) = T _ {2}^{2}$.

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 737-737; manuscript p. 241.

**Note (references).** (1) Dagenais, Marcel G. and Jean-Marie Dufour (1991): “Invariance, nonlinear models, and asymptotic tests,” *Econometrica*, 59, 1601-1615. · [DOI 10.2307/2938281](https://doi.org/10.2307/2938281)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3911-L3925)
