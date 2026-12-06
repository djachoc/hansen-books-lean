[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition 6.1

**Depends on:** none

**Statement.**
**Definition 6.1** A sequence of random vectors $Z _ {n} \in ℝ^{k}$ **converges in probability** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ } Z$ or alternatively $\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty} Z _ {n}=Z$, if for all ${\delta\gt0}$,

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\Vert Z _ {n}-Z\right\Vert \leq \delta\right]=1 . \qquad (6.1)
$$

We call $Z$ the **probability limit** (or **plim**) of $Z _ {n}$.

**Note (addendum).** Mathematical completion: When the limit $Z \in ℝ^{k}$ ($k \ge 1$) is non-degenerate, well-posedness of the event $\lbrace\Vert Z _ {n} - Z\Vert \le \delta\rbrace$ requires $Z _ {n}$ and $Z$ to be Borel-measurable random vectors defined on a common probability space $(\Omega, ℱ, ℙ)$ for each $n$ (`MeasureTheory.TendstoInMeasure` in `Mathlib`), whereas when $Z = c \in ℝ^{k}$ is deterministic (`hansen_2022_probabilitystatistics :: Definition 7.2`), $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ may live on sample-size-indexed probability spaces. Here $\Vert x\Vert = (\sum _ {j=1}^{k} x _ {j}^{2})^{1/2}$ is the Euclidean norm on $ℝ^{k}$ (for fixed $k$, all norms on $ℝ^{k}$ are equivalent and induce the same convergence in probability), and quantifying over all ${\delta \gt 0}$ makes (6.1) equivalent to $\lim _ {n \to \infty} ℙ[\Vert Z _ {n} - Z\Vert \gt \delta] = 0$ (or $\ge \delta$). The probability limit is unique $ℙ$-almost surely: if $Z _ {n} \xrightarrow{p} Z _ {1}$ and $Z _ {n} \xrightarrow{p} Z _ {2}$ on $(\Omega, ℱ, ℙ)$, then $\Vert Z _ {1} - Z _ {2}\Vert \le \Vert Z _ {1} - Z _ {n}\Vert + \Vert Z _ {n} - Z _ {2}\Vert$ gives $ℙ[\Vert Z _ {1} - Z _ {2}\Vert \gt \delta] \le ℙ[\Vert Z _ {n} - Z _ {1}\Vert \gt \delta/2] + ℙ[\Vert Z _ {n} - Z _ {2}\Vert \gt \delta/2] \to 0$ for every ${\delta \gt 0}$, whence $ℙ[Z _ {1} = Z _ {2}] = 1$ (and $c _ {1} = c _ {2}$ for deterministic limits).

**Note.** Section 6.2 Modes of Convergence. Source passage: Ch_06/Ch_06.md, lines 12-18; manuscript p. 156.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
