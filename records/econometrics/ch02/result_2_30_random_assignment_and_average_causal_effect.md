[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.30 random assignment and average causal effect)

**Depends on:** Definition 2.7, Definition (2.30 potential outcomes model)

**Regime.** Binary treatment assigned independently of the unobserved factor, with the expectations in the comparison defined.

**Delivers.** The difference in mean outcomes across treatment groups equals the average causal effect under independent assignment.

**Statement.**
To estimate the ACE a reasonable starting place is to compare average $Y$ for treated and untreated individuals. In our example this is the difference between the average wage among college graduates and high school graduates. This is the same as the coefficient in a regression of the outcome $Y$ on the treatment $D$. Does this equal the ACE?

The answer depends on the relationship between treatment $D$ and the unobserved component $U$. If $D$ is randomly assigned as in an experiment then $D$ and $U$ are independent and the regression coefficient equals the ACE. However, if $D$ and $U$ are dependent then the regression coefficient and ACE are different.

**Proof.**
To see this, observe that the difference between the average outcomes of the treated and untreated populations are

$$
    𝔼[Y \mid D=1]-𝔼[Y \mid D=0]=\int _ {ℝ^{\ell}} h(1, u) f(u \mid D=1) d u-\int _ {ℝ^{\ell}} h(1, u) f(u \mid D=0) d u
$$

where $f(u \mid D)$ is the conditional density of $U$ given $D$. If $U$ is independent of $D$ then $f(u \mid D)=f(u)$ and the above expression equals $\int _ {ℝ^{\ell}}(h(1, u)-h(0, u)) f(u) d u=$ ACE. However, if $U$ and $D$ are dependent this equality fails.

**Note (printed slip).** In the display for E[Y &#124; D = 1] − E[Y &#124; D = 0] the second integral is printed as ∫ h(1, u) f(u &#124; D = 0) du. Read ∫ h(0, u) f(u &#124; D = 0) du, as the next sentence requires (it obtains ∫ (h(1, u) − h(0, u)) f(u) du under independence).

**Note (addendum).** Mathematical completion (overlap/integrability hypotheses, density-free proof, and exact selection-bias decomposition): Complementing the printed-slip note ($h(0, u)$ in the second integral), make three foundational points explicit (Tsiatis (2006, Section 13.2); Freedman (2008, Theorem 1)): (1) *Exact hypotheses*: Assume $D \in \lbrace0, 1\rbrace$ satisfies non-degenerate overlap $0 \lt p := ℙ[D = 1] \lt 1$ (if $p \in \lbrace0, 1\rbrace$, one group mean is undefined and $(D, 1)^{\prime}$ has singular second-moment matrix) and $𝔼\vert Y(0)\vert \lt \infty$, $𝔼\vert Y(1)\vert \lt \infty$ (plus $𝔼[Y^{2}] \lt \infty$ to invoke `Theorem 2.10` for linear projection, though $\mathrm{cov}(D, Y)/\mathop{\mathrm{var}}\nolimits[D] = (𝔼[DY] - p𝔼[Y])/[p(1 - p)] = 𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0]$ holds under $𝔼\vert Y\vert \lt \infty$ whenever an intercept is included in the regression of $Y$ on $(D, 1)^{\prime}$!). (2) *Measure-theoretic proof and exact selection-bias decomposition without densities*: Using $Y = (1 - D)Y(0) + D Y(1)$, $D Y = D Y(1)$ gives $𝔼[Y \mid D = 1] = 𝔼[DY]/p = 𝔼[Y(1) \mid D = 1]$ and $(1 - D)Y = (1 - D)Y(0)$ gives $𝔼[Y \mid D = 0] = 𝔼[(1 - D)Y]/(1 - p) = 𝔼[Y(0) \mid D = 0]$. Adding and subtracting $𝔼[Y(0) \mid D = 1]$ yields the universal decomposition $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0]$ ${} = \mathrm{ATT} + (𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0])$ ${} = \mathrm{ACE} + (1 - p)(\mathrm{ATT} - \mathrm{ATU}) + (𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0])$, where $\mathrm{ATT} := 𝔼[Y(1) - Y(0) \mid D = 1]$ is the average treatment effect on the treated, $\mathrm{ATU} := 𝔼[Y(1) - Y(0) \mid D = 0]$, and $𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0]$ is baseline selection bias. (3) *Sufficiency of* $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$: Under $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U$ (or the weaker potential-outcome independence $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$, or even mean independence $𝔼[Y(d) \mid D] = 𝔼[Y(d)]$ for $d \in \lbrace0, 1\rbrace$), `hansen_2022_probabilitystatistics :: Theorem 4.5` (under independence) or `Theorem 2.3` with `Theorem 2.1` (under mean independence, via $𝔼[DY(1)] = 𝔼[D\thinspace 𝔼[Y(1) \mid D]]$) gives $𝔼[D Y(1)] = p𝔼[Y(1)]$ and $𝔼[(1 - D)Y(0)] = (1 - p)𝔼[Y(0)]$, so both baseline selection bias and $\mathrm{ATT} - \mathrm{ATU}$ vanish and $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0] = \mathrm{ACE}$ for arbitrary (discrete, continuous, or mixed) laws of $U$. Conversely, the text's claim that the regression coefficient and $\mathrm{ACE}$ differ whenever $D$ and $U$ are dependent holds only generically: with $U = (U _ {1}, U _ {2})$ for independent $U _ {1}, U _ {2} \sim \mathrm{N}(0, 1)$, $h(d, u) = d + u _ {1}$ and $D = \mathbb{1}\lbrace U _ {2} \gt 0\rbrace$, $D$ and $U$ are dependent, yet $(Y(0), Y(1)) = (U _ {1}, 1 + U _ {1}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$, so $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0] = \mathrm{ACE} = 1$.

**Note.** The text integrates the two group means against the treatment-specific densities and then invokes independence. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1707-1709; proof lines 1710-1716; manuscript p. 50.

**Note (references).** (1) Freedman, D. A. (2008). "On regression adjustments to experimental data." Advances in Applied Mathematics 40, 180-193. https://doi.org/10.1016/j.aam.2006.12.003 (Freedman 2008a in Lin (2013)). (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1954-L2081). Also: [`result_2_30_random_assignment_average_causal_meanIndep`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2083-L2122)
