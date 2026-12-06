[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition (14.3 Student-based interval)

**Depends on:** Definition 14.1, Definition 14.3, Definition 6.11

**Statement.**
A student-based $1-\alpha$ confidence interval is

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

where $q _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the student t distribution with some degree of freedom $r$.

**Note (addendum).** Mathematical completion: Well-posedness requires $\alpha \in (0, 1)$, real degrees of freedom $r \gt 0$ (so the $t _ {r}$ CDF $G _ {r} : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection with $G _ {r}(0) = 1/2$ and $q _ {1-\alpha/2}(r) = G _ {r}^{-1}(1 - \alpha/2) \in (0, \infty)$; `hansen_2022_econometrics :: Definition (5.10 symmetric coefficient interval)`, `hansen_2022_econometrics :: Theorem 5.9`), and $s(\widehat{\theta}) \ge 0$ almost surely. Regarding the claim in Sections 14.3 and 14.9 that (14.3) remains valid when $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ with $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: (1) if $r \gt 0$ is held fixed as $n \to \infty$, then $q _ {1-\alpha/2}(r) \gt Z _ {1-\alpha/2}$ implies $\lim _ {n\to\infty}ℙ[\theta \in C _ {n}] = 2\Phi(q _ {1-\alpha/2}(r)) - 1 \gt 1 - \alpha$ (conservative asymptotic validity $\ge 1 - \alpha$); (2) if $r = r _ {n} \to \infty$ with sample size (such as $r _ {n} = n - 1$ or $n - k$), representing $t _ {r _ {n}} = Z/\sqrt{Q _ {r _ {n}}/r _ {n}}$ (`Theorem 5.20`) with independent $Z \sim \mathrm{N}(0, 1)$ and $Q _ {r _ {n}} \sim \chi^{2} _ {r _ {n}} = \mathop{\mathrm{Gamma}}\nolimits(r _ {n}/2, 1/2)$ (`Result (3.17 gamma special cases and rescaling)`) gives $𝔼[Q _ {r _ {n}}/r _ {n}] = 1$ and $\mathop{\mathrm{var}}\nolimits[Q _ {r _ {n}}/r _ {n}] = 2/r _ {n} \to 0$, so $Q _ {r _ {n}}/r _ {n} \xrightarrow{p} 1$ by Chebyshev's inequality and $t _ {r _ {n}} \xrightarrow{d} \mathrm{N}(0, 1)$ by `Theorem 7.7` and part 3 of `Theorem 8.7`; quantile convergence for continuous strictly increasing limit CDFs (van der Vaart (1998, Lemma 21.2)) then yields $c _ {n} := q _ {1-\alpha/2}(r _ {n}) \to Z _ {1-\alpha/2}$, and because $\Phi$ is continuous everywhere on $ℝ$, Pólya's uniform CDF convergence theorem (van der Vaart (1998, Lemma 2.11)) gives $\sup _ {x \in ℝ}\vert ℙ[\vert T _ {n}\vert \le x] - (2\Phi(x) - 1)\mathbb{1}\lbrace x \ge 0\rbrace\vert \to 0$, hence $ℙ[\vert T _ {n}\vert \le c _ {n}] = (2\Phi(c _ {n}) - 1) + o(1) \to 2\Phi(Z _ {1-\alpha/2}) - 1 = 1 - \alpha$ (`Definition 14.5`).

**Note.** The estimator and its standard error are those introduced at the start of Section 14.3. Later in the section the book says that the interval is exact when the t-ratio has an exact Student t distribution. Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 53-59; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
