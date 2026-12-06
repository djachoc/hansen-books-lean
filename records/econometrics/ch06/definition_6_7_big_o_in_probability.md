[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition (6.7 big O in probability)

**Depends on:** none

**Statement.**
Similarly, the notation $Z _ {n}=O _ {p}(1)$ (“big oh-P-one”) means that $Z _ {n}$ is bounded in probability. Precisely, for any ${\epsilon\gt0}$ there is a constant $M _ {\epsilon}\lt\infty$ such that

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}\right\vert\gt M _ {\epsilon}\right] \leq \epsilon .
$$

Furthermore, we write

$$
    Z _ {n}=O _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Defining $Z _ {n} = O _ {p}(a _ {n})$ via $a _ {n}^{-1}Z _ {n} = O _ {p}(1)$ requires $a _ {n} \ne 0$ (customarily $a _ {n} \gt 0$) for all sufficiently large $n$ (or, without division, $\forall \epsilon \gt 0,\thinspace \exists M _ {\epsilon} \lt \infty,\thinspace \limsup _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}\vert a _ {n}\vert] \le \epsilon$), and when $Z _ {n} \in ℝ^{k}$ is a random vector or matrix (as in `Theorem 6.11`), $\vert Z _ {n}\vert$ is replaced by the Euclidean/Frobenius norm $\Vert Z _ {n}\Vert$. When every $Z _ {n}$ is finite almost surely ($ℙ[\Vert Z _ {n}\Vert \lt \infty] = 1$ for all $n \ge 1$), this $\limsup _ {n \to \infty}$ definition is equivalent to uniform tightness ($\forall \epsilon \gt 0,\thinspace \exists M _ {\epsilon}^{\ast} \lt \infty,\thinspace \sup _ {n \ge 1} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}^{\ast}] \le \epsilon$), because any finitely many initial indices $1 \le n \lt N _ {\epsilon}$ are controlled via $\lim _ {M \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M] = 0$; in particular, every distributionally convergent sequence $Z _ {n} \xrightarrow{d} Z$ in $ℝ^{k}$ satisfies $Z _ {n} = O _ {p}(1)$ (`hansen_2022_probabilitystatistics :: Definition (8.14 boundedness in probability)` and `hansen_2022_probabilitystatistics :: Result (8.14 distributional convergence implies stochastic boundedness)`; Prokhorov's Theorem in Billingsley (1999, Theorem 5.2)).

**Note.** At the start of Section 6.7, Hansen specifies that Zₙ are random variables and aₙ are constants. Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 144-156; manuscript p. 160.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
