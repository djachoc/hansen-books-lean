[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.12

**Depends on:** Definition (2.30 potential outcomes with covariates), Definition 2.8, Definition 2.9, Definition (2.14 regression derivative)

**Regime.** Structural potential outcomes model with binary treatment and conditional independence given X. No additional moment condition stated. Inherited: Definition 2.9.

**Delivers.** Identification of the conditional average causal effect by the regression difference between treatment levels.

**Statement.**
**Theorem 2.12** In the structural model (2.54), the Conditional Independence Assumption implies $\nabla m(d, x)=\mathrm{ACE}(x)$, that the regression derivative with respect to treatment equals the conditional ACE.

**Referenced equations:**

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Proof.**
The CIA implies that the conditional density of $U$ given $(D, X)$ only depends on $X$, thus $f(u \mid D, X)=$ $f(u \mid X)$. This implies that the regression of $Y$ on $(D, X)$ equals

$$
    \begin{aligned}
    m(d, x) & =𝔼[Y \mid D=d, X=x] \cr
    & =𝔼[h(d, x, U) \mid D=d, X=x] \cr
    & =\int h(d, x, u) f(u \mid x) d u .
    \end{aligned}
$$

Under the CIA the treatment effect measured by the regression is

$$
    \begin{aligned}
    \nabla m(d, x) & =m(1, x)-m(0, x) \cr
    & =\int h(1, x, u) f(u \mid x) d u-\int h(0, x, u) f(u \mid x) d u \cr
    & =\int C(x, u) f(u \mid x) d u \cr
    & =\mathop{\mathrm{ACE}}\nolimits(x). \qquad (2.55)
    \end{aligned}
$$

This is the conditional ACE. Thus under the CIA the regression coefficient equals the ACE.

We deduce that the regression of $Y$ on $(D, X)$ reveals the causal impact of treatment when the CIA holds. This means that regression analysis can be interpreted causally when we can make the case that the regressors $X$ are sufficient to control for factors which are correlated with treatment.

**Note (addendum).** Mathematical completion (strict overlap & integrability hypotheses, overlap-failure counterexample, general measure-theoretic proof, and variance-weighted linear projection): Three essential completions make `Theorem 2.12` Lean-4-ready (Rosenbaum and Rubin (1983, Theorem 4, with balancing score $b(x) = x$); Tsiatis (2006, Section 13.3)): (1) *Omitted hypotheses and counterexample*: In addition to `Definition 2.9` ($D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$, or the weaker conditional mean independence $𝔼[Y(d) \mid D, X] = 𝔼[Y(d) \mid X]$ $ℙ$-a.s. for $d \in \lbrace0, 1\rbrace$ where $Y(d) := h(d, X, U){}$), well-posedness and identification require (a) integrability $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$ (so $𝔼\vert Y\vert \le 𝔼\vert Y(0)\vert + 𝔼\vert Y(1)\vert \lt \infty$), and (b) *strict overlap (positivity)* $0 \lt p(X) \lt 1$ $ℙ$-almost surely for the propensity score $p(X) := ℙ[D = 1 \mid X] = 𝔼[D \mid X]$! Counterexample when overlap is omitted: let $X \sim \mathrm{N}(0, 1)$, $U \sim \mathrm{N}(0, 1)$ independent of $X$, $Y(d) = X + U + d(1 + X^{2})$, and deterministic assignment $D := \mathbb{1}\lbrace X \gt 0\rbrace$; conditional on $X$, $D$ is constant and therefore *trivially* independent of $U$ ($D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ holds!), yet for $x \gt 0$ we have $p(x) = 1$ so $\lbrace D = 0, X \gt 0\rbrace$ has probability ${0}$ and $m(0, x) = 𝔼[Y \mid D = 0, X = x]$ is completely arbitrary on $(0, \infty)$ (`Theorem 2.13`), while $m(1, x)$ is arbitrary on $(-\infty, 0]$, leaving $\mathrm{ACE}(x)$ unidentified everywhere! (2) *General measure-theoretic proof without densities*: Assume $𝔼\vert Y(0)\vert \lt \infty$, $𝔼\vert Y(1)\vert \lt \infty$, $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D \mid X$, and $0 \lt p(X) \lt 1$ $ℙ$-a.s. By `Definition 2.9` (extended from indicators $B \in ℬ(ℝ)$ to $Y(1) = Y(1)^{+} - Y(1)^{-} \in L^{1}(ℙ)$ via simple functions and conditional monotone convergence; Davidson (1994, Theorem 10.15)), $𝔼[DY(1) \mid X] = 𝔼[D \mid X]𝔼[Y(1) \mid X] = p(X)𝔼[Y(1) \mid X]$ $ℙ$-a.s. Simultaneously, since $D \in \lbrace0, 1\rbrace$ gives $Y = (1 - D)Y(0) + D Y(1)$, $D Y = D Y(1)$, and $m(D, X) := 𝔼[Y \mid D, X] = (1 - D)m(0, X) + Dm(1, X)$ $ℙ$-a.s., `Theorem 2.2` and `Theorem 2.3` yield $𝔼[DY(1) \mid X] = 𝔼[DY \mid X] = 𝔼[𝔼[DY \mid D, X] \mid X] = 𝔼[Dm(D, X) \mid X] = 𝔼[Dm(1, X) \mid X] = p(X)m(1, X)$ $ℙ$-a.s. Dividing by $p(X) \gt 0$ $ℙ$-a.s. gives $m(1, X) = 𝔼[Y(1) \mid X]$ $ℙ$-a.s.; symmetrically, $𝔼[(1 - D)Y(0) \mid X] = (1 - p(X))𝔼[Y(0) \mid X] = (1 - p(X))m(0, X)$ divided by $1 - p(X) \gt 0$ $ℙ$-a.s. gives $m(0, X) = 𝔼[Y(0) \mid X]$ $ℙ$-a.s. Subtracting yields $\nabla _ {D} m(d, X) = m(1, X) - m(0, X) = 𝔼[Y(1) - Y(0) \mid X] = \mathrm{ACE}(X)$ $ℙ$-a.s. (`Theorem 2.1` then identifies $\mathrm{ACE} = 𝔼[m(1, X) - m(0, X)]$, and under $p(X) \lt 1$ $ℙ$-a.s. with $ℙ[D = 1] \gt 0$, $\mathrm{ATT} = 𝔼[m(1, X) - m(0, X) \mid D = 1]$). (3) *Nonparametric CEF vs additive linear projection*: Caution that the proof's sentence "under the CIA the regression coefficient equals the ACE" applies to the nonparametric CEF contrast $m(1, x) - m(0, x) = \mathrm{ACE}(x)$ (or constant-effect linear CEFs), whereas in an *additive* linear projection $Y = D\beta _ {D} + X^{\prime}\beta _ {X} + e$ (with ${1}$ in $X$, under `Assumption 2.1`) when $\mathrm{ACE}(X)$ varies with $X$ and $p(X) = 𝒫[D \mid X]$ is linear in $X$ (e.g. saturated covariates), `Result (2.23 coefficient decomposition)` (FWL) gives $(D - p(X))$ orthogonal to $X$ and hence $\beta _ {D} = \frac{𝔼[(D - p(X))Y]}{𝔼[(D - p(X))^{2}]} = \frac{𝔼[𝔼[(D - p(X))(m(0, X) + D\thinspace\mathrm{ACE}(X)) \mid X]]}{𝔼[\mathop{\mathrm{var}}\nolimits(D \mid X)]} = \frac{𝔼[p(X)(1 - p(X))\thinspace\mathrm{ACE}(X)]}{𝔼[p(X)(1 - p(X))]}$, a conditional-treatment-variance-weighted average of $\mathrm{ACE}(X)$ rather than $\mathrm{ACE}$ (Angrist (1998, Theorem 1); Aronow and Samii (2016, Theorem 1); cf. Lin (2013, Theorem 1; completely randomized design) for recovering $\mathrm{ACE}$ via demeaned $D(X - 𝔼[X])$ interactions).

**Note.** The argument immediately before the box conditions on the covariates, then differences the two treatment-specific expectations. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1794-1794; proof lines 1769-1792; manuscript p. 53.

**Note (references).** (1) Angrist, Joshua D. (1998): “Estimating the labor market impact of voluntary military service using Social Security data on military applicants,” *Econometrica*, 66, 249-288. · [DOI 10.2307/2998558](https://doi.org/10.2307/2998558) (2) Aronow, Peter M. and Cyrus Samii (2016): “Does regression produce representative estimates of causal effects?” *American Journal of Political Science*, 60, 250-267. · [DOI 10.1111/ajps.12185](https://doi.org/10.1111/ajps.12185) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Lin, W. (2013). "Agnostic notes on regression adjustments to experimental data: Reexamining Freedman's critique." The Annals of Applied Statistics 7(1), 295-318. · [DOI 10.1214/12-AOAS583](https://doi.org/10.1214/12-AOAS583) (5) Rosenbaum, Paul R. and Donald B. Rubin (1983): “The central role of the propensity score in observational studies for causal effects,” *Biometrika*, 70, 41-55. · [DOI 10.1093/biomet/70.1.41](https://doi.org/10.1093/biomet/70.1.41) (6) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2154-L2348). Also: [`theorem_2_12_meanIndep`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2350-L2587)
