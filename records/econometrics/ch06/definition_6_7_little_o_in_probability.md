[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition (6.7 little o in probability)

**Depends on:** Definition 6.1

**Statement.**
Let $Z _ {n}$ and $a _ {n}, n=1,2, \ldots$ be sequences of random variables and constants. The notation

$$
    Z _ {n}=o _ {p}(1)
$$

(“small oh-P-one”) means that $Z _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$. We also write

$$
    Z _ {n}=o _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=o _ {p}(1)$.

**Note (addendum).** Mathematical completion: Defining $Z _ {n} = o _ {p}(a _ {n})$ via the ratio $a _ {n}^{-1}Z _ {n} = o _ {p}(1)$ implicitly requires the deterministic rate sequence to satisfy $a _ {n} \ne 0$ (customarily $a _ {n} \gt 0$) for all $n \ge 1$ (or for all $n \ge N _ {0}$); in `Mathlib`, the division-free formulation $\forall \delta \gt 0,\thinspace \lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt \delta \vert a _ {n}\vert] = 0$ avoids dividing by $a _ {n}$ and extends simultaneously to random vectors or matrices $Z _ {n} \in ℝ^{k}$ via the Euclidean/Frobenius norm $\Vert Z _ {n}\Vert$ (cf. `hansen_2022_probabilitystatistics :: Definition (8.14 little o in probability)`). Note also that the `=` sign in $Z _ {n} = o _ {p}(a _ {n})$ is asymmetric set-membership notation ($Z _ {n} \in o _ {p}(a _ {n}){}$).

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 130-142; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
