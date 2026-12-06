[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.17 third through sixth moments)

**Depends on:** Definition (6.17 normalized sample mean), Result (6.17 cumulants of the normalized sample mean), Result (2.24 cumulants and central moments)

**Regime.** i.i.d. centered observations, using cumulants through the indicated order.

**Delivers.** Finite-sample formulas for the third through sixth moments.

**Statement.**

$$
    𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \qquad (6.4)
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \kappa _ {2}^{2} \cr
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \kappa _ {2}^{3} . \qquad (6.5)
    \end{aligned}
$$

Since $\kappa _ {2}=\sigma^{2}$ and $\mu _ {3}=\kappa _ {3}$, the first two expressions are identical to (6.2) and (6.3). The last two give the exact fifth and sixth moments of $Z _ {n}$, expressed in terms of the cumulants of $X$ and the sample size $n$.

**Referenced equations:**

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{\mu _ {3}}{n^{1 / 2}} . \qquad (6.2)
$$

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{\mu _ {4}}{n}+3 \sigma^{4}\left(\frac{n-1}{n}\right)=3 \sigma^{4}+\frac{\kappa _ {4}}{n} \qquad (6.3)
$$

**Proof.**
Rescaling, we find that the $r^{t h}$ cumulant of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is $\kappa _ {r} / n^{r / 2-1}$.
Using the relations between central moments and cumulants described in Section 2.24, we deduce that the $3^{r d}$ through $6^{t h}$ moments of $Z _ {n}$ are

$$
    𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \qquad (6.4)
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \kappa _ {2}^{2} \cr
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \kappa _ {2}^{3} . \qquad (6.5)
    \end{aligned}
$$

**Note (printed slip).** The fifth-moment line prints κ₅/n^(3/2) − 10κ₃κ₂/n^(1/2); read κ₅/n^(3/2) + 10κ₃κ₂/n^(1/2), because the fifth central moment is κ₅ + 10κ₃κ₂ (Section 2.24).

**Note (addendum).** Mathematical completion: For $n \ge 1$ and i.i.d. observations (with arbitrary finite mean $\mu$), the characteristic-function derivation in `Result (6.17 cumulants of the normalized sample mean)` (via Bass (2024, Proposition 21.43)) shows that no MGF assumption is needed, establishing the exact sharp moment thresholds: (6.4) holds under $𝔼\vert X\vert^{3} \lt \infty$, the fourth-moment formula holds under $𝔼[X^{4}] \lt \infty$, the fifth-moment formula holds under $𝔼\vert X\vert^{5} \lt \infty$, and (6.5) holds under $𝔼[X^{6}] \lt \infty$. Explicitly, setting $\tilde{\kappa} _ {1} = \kappa _ {1}(Z _ {n}) = 0$ and $\tilde{\kappa} _ {m} = \kappa _ {m}(Z _ {n}) = \kappa _ {m}/n^{m/2-1}$ ($m \ge 2$) in `Result (2.24 cumulants and central moments)` gives $𝔼[Z _ {n}^{3}] = \tilde{\kappa} _ {3} = \kappa _ {3}/n^{1/2}$, $𝔼[Z _ {n}^{4}] = \tilde{\kappa} _ {4} + 3\tilde{\kappa} _ {2}^{2} = \kappa _ {4}/n + 3\kappa _ {2}^{2}$, $𝔼[Z _ {n}^{5}] = \tilde{\kappa} _ {5} + 10\tilde{\kappa} _ {3}\tilde{\kappa} _ {2} = \kappa _ {5}/n^{3/2} + 10\kappa _ {3}\kappa _ {2}/n^{1/2}$ (with the corrected plus sign noted in the printed slip), and $𝔼[Z _ {n}^{6}] = \tilde{\kappa} _ {6} + 15\tilde{\kappa} _ {4}\tilde{\kappa} _ {2} + 10\tilde{\kappa} _ {3}^{2} + 15\tilde{\kappa} _ {2}^{3} = \kappa _ {6}/n^{2} + (15\kappa _ {4}\kappa _ {2} + 10\kappa _ {3}^{2})/n + 15\kappa _ {2}^{3}$ (which underpin the Edgeworth expansions in Section 9.7 and bootstrap refinements in `hansen_2022_econometrics :: Result (10.20 bootstrap quantile accuracy)`).

**Note.** The argument starts with the rescaling formula from the immediately preceding cumulant result, then applies the moment–cumulant relations through the four displayed expressions. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 707-724; proof lines 704-722; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L540-L633). Also: [`result_6_17_third_through_sixth_moments_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1584-L1668), [`result_6_17_third_through_sixth_moments_fifth_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1670-L1725)
