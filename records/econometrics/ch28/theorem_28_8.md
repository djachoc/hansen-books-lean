[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.8

**Depends on:** Definition (28.12 parsimonious models), Definition 28.3, Definition (28.12 information criterion class), Theorem 28.6

**Regime.** Finite candidate set $\overline{ℳ}$ under standard MLE regularity conditions with $\mathrm{LR}=O _ p(1)$ between any two true models, $c(n,K)=o(n)$, and $c(n,K _ 2)-c(n,K _ 1)\to\infty$ for all $K _ 2\gt K _ 1$ as $n\to\infty$.

**Delivers.** Consistency for parsimonious models $ℙ[\widehat{ℳ}\in\overline{ℳ}^0]\to 1$.

**Statement.**
**Theorem 28.8** Under standard regularity conditions for maximum likelihood estimation, selection based on IC is consistent for parsimonious models if for all $K _ {2}\gt K _ {1}$

$$
    c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right) \rightarrow \infty \qquad (28.16)
$$

as $n \rightarrow \infty$, yet $c(n, K)=o(n)$ as $n \rightarrow \infty$.

**Proof.**
Since $c(n, K)=o(n)$ the procedure is model selection consistent. Take two models $ℳ _ {1}, ℳ _ {2} \in \overline{ℳ}^{\ast}$ with $K _ {1}\lt K _ {2}$. Since both models are true then $\mathrm{LR}=O _ {p}(1)$. Fix ${\epsilon\gt0}$. There is a $B\lt\infty$ such that $\mathrm{LR} \leq B$ with probability exceeding $1-\epsilon$. By (28.16) there is an $n$ sufficiently large such that $c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\gt B$. Thus

$$
    ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] \leq ℙ\left[\mathop{\mathrm{LR}}\nolimits\gt\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \leq ℙ[\mathop{\mathrm{LR}}\nolimits\gt B] \leq \epsilon .
$$

Since $\epsilon$ is arbitrary $ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] \longrightarrow 0$ as claimed.

**Note (addendum).** Mathematical completion: Assume the hypotheses of `Theorem 28.6` ($\overline{ℳ}$ finite, $\overline{ℳ}^{\ast} \ne \varnothing$, strict KLIC separation for all false models $ℳ \notin \overline{ℳ}^{\ast}$) and interior MLE quadratic expansions for every true model $ℳ _ {m} \in \overline{ℳ}^{\ast}$ ($\theta _ {m,0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {m})$ with $2(\ell _ {m,n}(\widehat{\theta} _ {m}) - \ell _ {m,n}(\theta _ {m,0})) = O _ {p}(1)$, e.g. $\xrightarrow{d} \chi _ {K _ {m}}^{2}$ by Wilks's theorem `hansen_2022_probabilitystatistics :: Theorem 13.6`). Notice that in the proof, $\mathrm{LR} := 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \le O _ {p}(1)$ does *not* require $ℳ _ {1} \subset ℳ _ {2}$ to be nested: pick *any* parsimonious true model $ℳ _ {1} \in \overline{ℳ}^{0}$ ($K _ {1} = K _ {\min}$) and any non-parsimonious true model $ℳ _ {2} \in \overline{ℳ}^{\ast} \setminus \overline{ℳ}^{0}$ ($K _ {2} \gt K _ {1}$). Since both $ℳ _ {1}$ and $ℳ _ {2}$ represent the true density $g _ {0}$, $\ell _ {1,n}(\theta _ {1,0}) = \sum _ {i=1}^{n}\log g _ {0}(Y _ {i}) = \ell _ {2,n}(\theta _ {2,0})$ a.s.; maximizing $\ell _ {1,n}$ gives $\ell _ {1,n}(\widehat{\theta} _ {1}) \ge \ell _ {1,n}(\theta _ {1,0}) = \ell _ {2,n}(\theta _ {2,0})$, whence $2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \le 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {2,n}(\theta _ {2,0})) = O _ {p}(1)$! Because $c(n, K _ {2}) - c(n, K _ {1}) \to +\infty$, $ℙ[\widehat{ℳ} = ℳ _ {2}] \le ℙ[\mathrm{IC} _ {2} \le \mathrm{IC} _ {1}] = ℙ[2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \ge c(n, K _ {2}) - c(n, K _ {1})] \to 0$. Combining this across the finitely many $ℳ _ {2} \in \overline{ℳ}^{\ast} \setminus \overline{ℳ}^{0}$ with $ℙ[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \to 0$ from `Theorem 28.6` gives $ℙ[\widehat{ℳ} \in \overline{ℳ}^{0}] \to 1$ (Schwarz (1978); Nishii (1984); Hannan and Quinn (1979) show $c(n, K) = 2K\log\log n$ is the slow-growth threshold for strong a.s. consistency).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 594-600; proof lines 1748-1754; manuscript p. 885.

**Note (references).** (1) Hannan, Edward J. and Barry G. Quinn (1979): “The determination of the order of an autoregression,” *Journal of the Royal Statistical Society: Series B*, 41, 190-195. · [DOI 10.1111/j.2517-6161.1979.tb01072.x](https://doi.org/10.1111/j.2517-6161.1979.tb01072.x) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Nishii, Ryuei (1984): “Asymptotic properties of criteria for selection of variables in multiple regression,” *The Annals of Statistics*, 12, 758-765. · [DOI 10.1214/aos/1176346522](https://doi.org/10.1214/aos/1176346522) (4) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L298-L340). Proved: the result, given the limits of the normalized maximized likelihoods and a limit or bound for the likelihood ratio between nested true models. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_8`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L214-L296)
