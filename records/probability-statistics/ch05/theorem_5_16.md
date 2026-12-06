[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.16

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.13

**Regime.** Jointly normal blocks with positive definite marginal covariance matrices. No additional moment condition is stated.

**Delivers.** Both conditional normal distributions, including their means and covariances.

**Statement.**
**Theorem 5.16** If $(Y, X)$ are multivariate normal

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y} & \Sigma _ {Y X} \cr
    \Sigma _ {X Y} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

with $\Sigma _ {Y Y}\gt0$ and $\Sigma _ {X X}\gt0$ then the conditional distributions are

$$
    \begin{aligned}
    & Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) \cr
    & X \mid Y \sim \mathrm{\nobreakspace N}\left(\mu _ {X}+\Sigma _ {X Y} \Sigma _ {Y Y}^{-1}\left(Y-\mu _ {Y}\right), \Sigma _ {X X}-\Sigma _ {X Y} \Sigma _ {Y Y}^{-1} \Sigma _ {Y X}\right) .
    \end{aligned}
$$

**Proof.**
By Theorem 5.15 and matrix multiplication

$$
    \left[\begin{array}{cc}
    𝑰 & -\Sigma _ {Y X} \Sigma _ {X X}^{-1} \cr
    0 & 𝑰
    \end{array}\right]\binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \mu _ {X}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y} & 0 \cr
    0 & \Sigma _ {X X}
    \end{array}\right)\right) .
$$

The zero covariance shows that $Y-\Sigma _ {Y X} \Sigma _ {X X}^{-1} X$ is independent of $X$ and distributed

$$
    \mathrm{N}\left(\mu _ {Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \mu _ {X}, \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) .
$$

This implies

$$
    Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right)
$$

as stated. The result for $X \mid Y$ is found by symmetry.

**Note (addendum).** Mathematical completion: Notice first that the conditional law of $Y \mid X$ requires *only* $\Sigma _ {XX} \gt 0$ (not $\Sigma _ {YY} \gt 0$), while $X \mid Y$ requires only $\Sigma _ {YY} \gt 0$ (Lütkepohl (2005, Proposition B.1); `hansen_2022_econometrics :: Theorem 5.3`; `hansen_2022_econometrics :: Result (5.4 joint normality implies a normal linear CEF)`). For the lower block-triangular transformation $𝑳 = \bigl[\substack{𝑰 _ {d _ {Y}}\cr 𝟎}\mkern4mu \substack{-\Sigma _ {YX}\Sigma _ {XX}^{-1}\cr 𝑰 _ {d _ {X}}}\bigr]$ in the proof (with $\Sigma _ {XY} = \Sigma _ {YX}'$), block multiplication gives $𝑳\Sigma 𝑳' = \mathop{\mathrm{diag}}\nolimits(\Sigma _ {YY\cdot X}, \Sigma _ {XX})$ where the Schur complement $\Sigma _ {YY\cdot X} := \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} = \mathop{\mathrm{var}}\nolimits[Y - \Sigma _ {YX}\Sigma _ {XX}^{-1}X] \ge 0$ is always symmetric positive semidefinite (Horn and Johnson (2012, Theorem 7.7.9)), and is strictly positive definite ($\Sigma _ {YY\cdot X} \gt 0$, so $Y \mid X$ has a Lebesgue density on $ℝ^{d _ {Y}}$) if and only if the joint covariance ${\Sigma \gt 0}$ (Horn and Johnson (2012, Theorem 7.7.7), since $\det \Sigma = \det(\Sigma _ {XX})\det(\Sigma _ {YY\cdot X}){}$). Under $\Sigma _ {YY} \gt 0$ and $\Sigma _ {XX} \gt 0$ alone, $\Sigma _ {YY\cdot X}$ can be singular (e.g., $Y = X$ gives $\Sigma _ {YY\cdot X} = 𝟎$), so deducing $U := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X}) \perp X$ from $\mathop{\mathrm{cov}}\nolimits(U, X) = 𝟎$ relies on the singular-covariance version of `Theorem 5.13`; by $U \perp X$ and Tonelli's theorem (Bass (2024, Theorem 11.3)), the Markov kernel $\kappa(x, B) := ℙ(\mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{-1}(x - \mu _ {X}) + U \in B)$ ($x \in ℝ^{d _ {X}}$, $B \in ℬ(ℝ^{d _ {Y}}){}$) satisfies $ℙ(X \in A, Y \in B) = \int _ {A}\kappa(x, B)\thinspace ℙ _ {X}(dx)$ for all Borel $A, B$, furnishing a version of the regular conditional distribution $Y \mid X = x$ even when $\Sigma _ {YY\cdot X}$ is singular. More generally, if $\Sigma _ {XX} \ge 0$ itself is **singular**, positive semidefiniteness of $\Sigma$ implies $\mathop{\mathrm{col}}\nolimits(\Sigma _ {XY}) \subset \mathop{\mathrm{col}}\nolimits(\Sigma _ {XX})$ by Horn and Johnson (2012, Observation 7.1.10), so the Moore–Penrose generalized inverse $\Sigma _ {XX}^{+}$ (Magnus and Neudecker (2019, Definition 2.1); Magnus and Neudecker (2019, Theorem 2.5); `hansen_2022_econometrics :: Definition (A.6 Moore-Penrose generalized inverse)`) satisfies $\Sigma _ {XX}\Sigma _ {XX}^{+}\Sigma _ {XY} = \Sigma _ {XY}$ and $\Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XX} = \Sigma _ {YX}$. Setting $U^{+} := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{+}(X - \mu _ {X})$ gives $\mathop{\mathrm{cov}}\nolimits(U^{+}, X) = \Sigma _ {YX} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XX} = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[U^{+}] = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XY} \ge 0$, whence $U^{+} \perp X$ by `Theorem 5.13` and $Y \mid X \sim \mathrm{N}\bigl(\mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{+}(X - \mu _ {X}),\thinspace \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{+}\Sigma _ {XY}\bigr)$ almost surely (Lütkepohl (2005, Proposition B.1)).

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 252-268; proof lines 538-562; manuscript p. 118.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L492-L644). Also: [`theorem_5_16_snd`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L754-L772), [`theorem_5_16`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L728-L752)
