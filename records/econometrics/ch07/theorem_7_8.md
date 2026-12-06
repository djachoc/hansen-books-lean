[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.8

**Depends on:** Assumption 7.1, Definition (7.10 plug-in parameter transformation), Theorem 7.1, Theorem 6.6

**Regime.** i.i.d., finite second moments, positive definite regressor moment matrix and continuity at the true coefficient. Inherited: Assumption 7.1.

**Delivers.** Consistency of the plug-in transformation.

**Statement.**
**Theorem 7.8** Under Assumption 7.1, if $r(\beta)$ is continuous at the true value of $\beta$ then as $n \rightarrow \infty, \widehat{\theta} \xrightarrow[p]{ } \theta$.

**Proof.**
By the continuous mapping theorem (Theorem 6.6) and the fact $\widehat{\beta} \xrightarrow[p]{ } \beta$ we can deduce that $\widehat{\theta}$ is consistent for $\theta$ if the function $r(\cdot)$ is continuous.

**Note (addendum).** Mathematical completion: Assume $r : ℝ^{k} \to ℝ^{q}$ (or a Borel-measurable extension of $r : U \to ℝ^{q}$ from an open neighborhood $U \ni \beta$) is $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable and continuous at the true $\beta$ (continuity at the single point $\beta$ without Borel measurability away from $\beta$ does not ensure measurability of $r(\widehat{\beta})$, `Theorem 6.6` completion). Since `Theorem 7.1` gives $\widehat{\beta} \xrightarrow{p} \beta$ under `Assumption 7.1`, `Theorem 6.6` (`hansen_2022_probabilitystatistics :: Theorem 7.7`) yields $\widehat{\theta} = r(\widehat{\beta}) \xrightarrow{p} r(\beta) = \theta$. Continuity at $\beta$ cannot be dropped: under `Assumption 7.2` with $V _ {11} \gt 0$ and $\beta _ {1} = 0$, the threshold indicator $r(b) = \mathbb{1}\lbrace b _ {1} \gt 0\rbrace$ gives $\widehat{\theta} = \mathbb{1}\lbrace\sqrt{n}\widehat{\beta} _ {1} \gt 0\rbrace \xrightarrow{d} \mathrm{Bernoulli}(1/2) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = r(0)$.

**Note.** The preceding sentence applies continuous mapping to the consistent coefficient estimator. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 637-637; proof lines 635-635; manuscript p. 175.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L173-L183)
