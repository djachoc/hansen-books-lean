[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.30 observation of potential outcomes)

**Depends on:** Definition 2.6, Definition (2.30 potential outcomes model)

**Regime.** Binary treatment with one realized outcome per individual.

**Delivers.** Only the potential outcome corresponding to realized treatment is observed.

**Statement.**
Consequently the causal effect $C(U)$ is unobserved.

**Referenced equations:**

$$
    C(U)=Y(1)-Y(0)=h(1, U)-h(0, U), \qquad (2.53)
$$

**Proof.**
The causal effect of treatment $C(U)$ defined in (2.53) is heterogeneous and random as the potential outcomes $Y(0)$ and $Y(1)$ vary across individuals. Also, we do not observe both $Y(0)$ and $Y(1)$ for a given individual, but rather only the realized value

$$
    Y=\left\lbrace\begin{array}{lll}
    Y(0) & \text { if } & D=0 \cr
    Y(1) & \text { if } & D=1 .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: For binary $D \in \lbrace0, 1\rbrace$, the observation rule writes algebraically as the switching (consistency) identity $Y = (1 - D)Y(0) + D Y(1) = Y(0) + D C(U)$ (Rubin (1974); Holland (1986) "Fundamental Problem of Causal Inference"). For every realization $\omega \in \Omega$, $D(\omega) = 1$ reveals $Y(1)(\omega)$ while censoring $Y(0)(\omega)$, and $D(\omega) = 0$ reveals $Y(0)(\omega)$ while censoring $Y(1)(\omega)$; consequently, neither $C(U)(\omega) = Y(1)(\omega) - Y(0)(\omega)$ at the individual level nor the joint copula of $(Y(0), Y(1))$ (hence $\mathop{\mathrm{var}}\nolimits[C(U)] = \mathop{\mathrm{var}}\nolimits[Y(1)] + \mathop{\mathrm{var}}\nolimits[Y(0)] - 2\mathop{\mathrm{cov}}\nolimits(Y(1), Y(0)){}$) is point-identified from $(Y, D)$ even under random assignment, although the marginal laws of $Y(1)$ and $Y(0)$—and hence linear functionals such as $𝔼[Y(1)] - 𝔼[Y(0)]$—are identified.

**Note.** The paragraph and cases display before Table 2.3 give the observation rule for the two potential outcomes. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1684-1684; proof lines 1676-1683; manuscript p. 50.

**Note (references).** (1) Holland, Paul W. (1986): “Statistics and causal inference,” *Journal of the American Statistical Association*, 81, 945-960. · [DOI 10.1080/01621459.1986.10478354](https://doi.org/10.1080/01621459.1986.10478354) (2) Rubin, Donald B. (1974): “Estimating causal effects of treatments in randomized and nonrandomized studies,” *Journal of Educational Psychology*, 66, 688-701. · [DOI 10.1037/h0037350](https://doi.org/10.1037/h0037350)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1941-L1952)
