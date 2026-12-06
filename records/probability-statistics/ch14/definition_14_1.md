[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.1

**Depends on:** Definition 6.5

**Statement.**
**Definition 14.1** An **interval estimator** of a real-valued parameter $\theta$ is an interval $C=[L, U]$ where $L$ and $U$ are statistics.

**Note (addendum).** Mathematical completion: Formally (Neyman (1937); `hansen_2022_econometrics :: Definition (5.10 point and interval estimators)`; `hansen_2022_econometrics :: Definition (7.13 interval estimator)`), on an $n$-observation sample space $(𝒳^{n}, ℬ^{n}, \lbrace ℙ _ {F} : F \in ℱ\rbrace)$, well-posedness requires $L, U : 𝒳^{n} \to ℝ$ (or extended-real $\overline{ℝ} = [-\infty, +\infty]$ to encompass one-sided intervals) to be $(ℬ^{n}, ℬ(\overline{ℝ}))$-measurable statistics (`Definition 6.5`) depending solely on the sample $X$ (free of unknown features of $F$) and satisfying $ℙ _ {F}[L(X) \le U(X)] = 1$ for every $F \in ℱ$ so that $C(X) = [L(X), U(X)]$ is a non-empty closed interval $ℙ _ {F}$-almost surely across the entire model class (on any sample realization with $L(X) \gt U(X)$, the closed interval $[L(X), U(X)] = \lbrace t \in ℝ : L(X) \le t \le U(X)\rbrace$ is empty). Borel measurability of $L$ and $U$ guarantees that for every deterministic $\theta \in ℝ$, the sectionwise coverage event $\lbrace\omega : \theta \in C(X(\omega))\rbrace = \lbrace L(X) \le \theta\rbrace \cap \lbrace\theta \le U(X)\rbrace$ belongs to $ℬ^{n}$. More generally, test inversion (`Definition (14.8 test inversion)`) and auxiliary randomization (`Exercise 14.7`) produce measurable set estimators $C : 𝒳^{n} \to 𝒫(\Theta)$ (`hansen_2022_econometrics :: Definition (7.13 set estimator)`) that need not be single bounded closed intervals.

**Note.** The paragraph after the definition explains that the endpoints are functions of the data and hence random. Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 11-11; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)
