[Econometrics: records](../README.md) / [`ch08`](README.md)

### Assumption 8.1

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
**Assumption 8.1** $𝑹^{\prime} \beta=𝒄$ where $𝑹$ is $k \times q$ with $\mathop{\mathrm{rank}}\nolimits(𝑹)=q$.

**Note (addendum).** Mathematical completion: In the semiparametric projection setup of Sections 8.6–8.11, $\beta = 𝑸 _ {XX}^{-1}𝔼[XY] \in ℝ^{k}$ is the unique population linear projection coefficient guaranteed by `Assumption 7.1`, and `Assumption 8.1` jointly imposes non-redundancy of the constraint matrix ($1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$) and exact population validity $𝑹^{\prime}\beta = 𝒄$ (relaxed in Section 8.13 to $𝑹^{\prime}\beta = 𝒄^{\ast}$).

**Note.** Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 396-396; manuscript p. 203.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L63-L69)
