[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.5

**Depends on:** Definition 14.4

**Statement.**
**Definition 14.5** An $1-\alpha$ **asymptotic confidence interval** for $\theta$ is an interval estimator $C=[L, U]$ with asymptotic coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ and requires pointwise asymptotic coverage $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = 1 - \alpha$ at each fixed $F \in ℱ$ (`hansen_2022_econometrics :: Definition (7.13 asymptotic coverage probability)`). As in `Definition 14.3`, standard asymptotic theory (van der Vaart (1998, Section 23.1); Lehmann and Romano (2005, Section 11.2)) also defines conservative $\text{level-}(1 - \alpha)$ asymptotic confidence sets by $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \ge 1 - \alpha$: for instance, when $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$, both the default rule (14.1) at $\alpha = 0.05$ (limiting coverage $2\Phi(2) - 1 \approx 0.95450 \gt 0.95$) and the Student interval (14.3) with fixed degrees of freedom $r \gt 0$ (limiting coverage $2\Phi(q _ {1-\alpha/2}(r)) - 1 \gt 1 - \alpha$) are valid conservatively under $\ge 1 - \alpha$ rather than exact equality.

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 31-31; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
