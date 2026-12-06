[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.24 extreme value transformations)

**Depends on:** Definition (3.24 Type I extreme value distribution), Definition (3.9 exponential distribution), Definition (3.15 logistic distribution)

**Regime.** One unit-scale exponential variable in the first construction and two independent Type I extreme value variables in the second.

**Delivers.** Extreme value law of a negative logarithm and logistic law of a difference.

**Statement.**
If $Y \sim \mathop{\mathrm{exponential}}\nolimits(1)$ then $X=-\log Y \sim$ Type I extreme value. If $X _ {1}$ and $X _ {2}$ are independent Type I extreme value, then $Y=X _ {1}-X _ {2} \sim$ Logistic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of extreme value and logistic transformations): (1) In the first claim, Type I extreme value refers specifically to the first (maximum) Gumbel form $F(x) = \exp(-\exp(-x))$ (whereas $+\log Y$ has the alternative minimum form $1 - \exp(-e^{x}){}$): for $Y \sim \mathop{\mathrm{exponential}}\nolimits(1)$ (`Definition (3.9 exponential distribution)`), $ℙ[Y \gt 0] = 1$ makes $X = -\log Y \in ℝ$ well-defined almost surely, and for all $x \in ℝ$, $ℙ[X \le x] = ℙ[Y \ge e^{-x}] = \exp(-e^{-x})$. (2) In the second claim, if $X _ {1}, X _ {2}$ are independent and both follow the maximum Gumbel form, setting $U _ {i} = \exp(-X _ {i})$ ($i = 1, 2$) gives independent $\mathop{\mathrm{exponential}}\nolimits(1)$ variables ($ℙ[U _ {i} \le u] = ℙ[X _ {i} \ge -\log u] = 1 - e^{-u}$ for $u \gt 0$), so $Y = X _ {1} - X _ {2} = \log U _ {2} - \log U _ {1} \sim \mathop{\mathrm{Logistic}}\nolimits$ by `Result (3.15 logistic transformations)` (and $M _ {X _ {1}-X _ {2}}(t) = \Gamma(1-t)\Gamma(1+t) = \frac{\pi t}{\sin(\pi t)}$ on $\vert t\vert \lt 1$, matching `Result (3.15 logistic moments)`); if $X _ {1}, X _ {2}$ instead follow the minimum Gumbel form, then $(-X _ {1}), (-X _ {2})$ are independent maximum Gumbel variables and $X _ {1} - X _ {2} = (-X _ {2}) - (-X _ {1}) \sim \mathop{\mathrm{Logistic}}\nolimits$ as well (explaining why two-alternative McFadden Gumbel utility maximization in companion `hansen_2022_econometrics :: Theorem 26.1` reduces to `hansen_2022_econometrics :: Definition (25.3 logit model)`).

**Note.** Section 3.24 Extreme Value Distribution. Source passage: Ch_03/Ch_03.md, lines 622-622; manuscript p. 67.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1418-L1428). Also: [`result_3_24_extreme_value_transformations_part1_min`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1430-L1440), [`result_3_24_extreme_value_transformations_part2_min`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1442-L1462)
