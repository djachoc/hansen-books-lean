[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.4

**Depends on:** Definition 13.9, Theorem 13.3

**Regime.** Random sample, real-valued parameter with a studentized estimator converging in distribution to standard normal as in (13.5).

**Delivers.** Asymptotic size at the selected level for upper-tail, lower-tail and two-sided tests of a scalar parameter.

**Statement.**
**Theorem 13.4** If (13.5) holds, then for $T=\left(\widehat{\theta}-\theta _ {0}\right) / s(\widehat{\theta})$

1. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta\gt\theta _ {0}$ rejects if $T\gt Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is the $1-\alpha$ quantile of the standard normal distribution.
2. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta\lt\theta _ {0}$ rejects if $T\lt Z _ {\alpha}$.
3. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ rejects if $\vert T\vert\gt Z _ {1-\alpha / 2}$.

These tests have asymptotic size $\alpha$.

**Proof.**
The same testing method applies to any real-valued hypothesis for which we can calculate a t-ratio. Let $\theta$ be a parameter of interest, $\widehat{\theta}$ its estimator, and $s(\widehat{\theta})$ its standard error. Under standard conditions

$$
    \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (13.5)
$$

Consequently under $ℍ _ {0}: \theta=\theta _ {0}$,

$$
    T=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

This implies that this t-statistic $T$ can be used identically as for the sample mean. Specifically, tests of $ℍ _ {0}$ compare $T$ with quantiles of the standard normal distribution.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, a sequence of measurable estimators $\widehat{\theta} = \widehat{\theta} _ {n}$ and standard errors $s(\widehat{\theta}) = s _ {n}$ satisfying $ℙ _ {F _ {0}}[s(\widehat{\theta}) \gt 0] \to 1$ under the null distribution $F _ {0}$ (with a measurable finite convention on $\lbrace s(\widehat{\theta}) \le 0\rbrace$), and that (13.5) holds **under $F _ {0}$** (where $\theta = \theta _ {0}$, typically via $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, V)$ with **strictly positive** asymptotic variance $V \gt 0$ and $\sqrt{n}\thinspace s(\widehat{\theta}) \xrightarrow{p} \sqrt{V} \gt 0$, so `Theorem 8.7` yields $T = (\widehat{\theta} - \theta _ {0})/s(\widehat{\theta}) \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$; compare `hansen_2022_econometrics :: Theorem 9.1`). In particular, when $\theta = h(\beta)$ is a smooth nonlinear functional estimated by $\widehat{\theta} = h(\widehat{\beta})$ via the delta method (`Theorem 8.11`), condition (13.5) requires the non-vanishing gradient condition $\nabla h(\beta _ {0})^{\prime}𝑽 _ {\beta}\nabla h(\beta _ {0}) \gt 0$—if $\nabla h(\beta _ {0}) = 0$ (for example $h(\beta) = \beta^{2}$ at $\beta _ {0} = 0$), $T \xrightarrow{d} \frac{1}{2}\vert\mathrm{N}(0, 1)\vert \ne \mathrm{N}(0, 1)$ and asymptotic size $\alpha$ fails (`hansen_2022_econometrics :: Theorem 9.2`). Under (13.5), continuity of the CDFs of $Z$ and $-Z$ on $ℝ$ and of $\vert Z\vert$ on $(0, \infty)$ together with `Definition 8.1` (van der Vaart (1998, Lemma 2.2)) and `Theorem 8.6` (van der Vaart (1998, Theorem 2.3)) yields $\lim _ {n \to \infty} ℙ _ {F _ {0}}[T \gt Z _ {1-\alpha}] = \lim _ {n \to \infty} ℙ _ {F _ {0}}[T \lt Z _ {\alpha}] = \lim _ {n \to \infty} ℙ _ {F _ {0}}[\vert T\vert \gt Z _ {1-\alpha/2}] = \alpha$.

**Note.** The preceding paragraph substitutes the null value into the studentized limit and applies the normal quantile rule used for a mean. Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 389-395; proof lines 375-387; manuscript p. 284-285.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L141-L196). Also: [`theorem_13_4_asymptoticSize`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L198-L232)
