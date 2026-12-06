[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition 7.2

**Depends on:** Definition 7.1

**Statement.**
**Definition 7.2** A sequence of random variables $Z _ {n} \in ℝ$ **converges in probability** to $c$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ } c$ or $\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty} Z _ {n}=c$, if for all ${\delta\gt0}$,

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

We call $c$ the **probability limit** (or **plim**) of $Z _ {n}$.

**Note (addendum).** Mathematical completion: For a deterministic finite constant $c \in ℝ$, each $Z _ {n}$ ($n \ge 1$) is a Borel-measurable real random variable on a (possibly sample-size-indexed) probability space $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ so that $\lbrace\vert Z _ {n} - c\vert \le \delta\rbrace \in ℱ _ {n}$, and $Z _ {n} \xrightarrow{p} c$ is equivalent to weak convergence $Z _ {n} \xrightarrow{d} c$ (`Result (8.2 convergence to a constant)`; Bass (2024, Proposition 21.32); van der Vaart (1998, Theorem 2.7)). The probability limit $c$ is unique, justifying $\mathop{\mathrm{plim}}\nolimits _ {n \to \infty} Z _ {n} = c$: if $Z _ {n} \xrightarrow{p} c _ {1}$ and $Z _ {n} \xrightarrow{p} c _ {2}$ with $c _ {1} \ne c _ {2}$, setting $\delta = \vert c _ {1} - c _ {2}\vert / 3 \gt 0$ makes $\lbrace\vert Z _ {n} - c _ {1}\vert \le \delta\rbrace$ and $\lbrace\vert Z _ {n} - c _ {2}\vert \le \delta\rbrace$ disjoint, giving the contradiction $2 = \lim _ {n \to \infty}(ℙ _ {n}[\vert Z _ {n} - c _ {1}\vert \le \delta] + ℙ _ {n}[\vert Z _ {n} - c _ {2}\vert \le \delta]) \le 1$. When $Z _ {n}$ and a target random variable $Z$ live on a common probability space $(\Omega, ℱ, ℙ)$ (as in `Example (7.6 Example 1)` and companion `hansen_2022_econometrics :: Definition 6.1`; `MeasureTheory.TendstoInMeasure` in `Mathlib`), $Z _ {n} \xrightarrow{p} Z$ means $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - Z\vert \le \delta] = 1$ for all ${\delta \gt 0}$, and $Z$ is unique $ℙ$-almost surely since $ℙ[\vert Z _ {1} - Z _ {2}\vert \gt \delta] \le ℙ[\vert Z _ {n} - Z _ {1}\vert \gt \delta / 2] + ℙ[\vert Z _ {n} - Z _ {2}\vert \gt \delta / 2] \to 0$ for every ${\delta \gt 0}$.

**Note.** The immediately following display gives the equivalent vanishing upper-tail probability. Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 55-61; manuscript p. 151.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
