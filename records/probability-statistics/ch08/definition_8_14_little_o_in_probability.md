[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 little o in probability)

**Depends on:** Definition 7.2

**Statement.**
We now introduce similar concepts for sequences of random variables. Let $Z _ {n}$ and $a _ {n}, n=1,2,\ldots$ be sequences of random variables and constants, respectively. The notation

$$
    Z _ {n}=o _ {p}(1)
$$

("small oh-P-one") means that $Z _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$. For example, for any consistent estimator $\widehat{\theta}$ for $\theta$ we can write

$$
    \widehat{\theta}=\theta+o _ {p}(1) .
$$

We also write

$$
    Z _ {n}=o _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=o _ {p}(1)$.

**Note (addendum).** Mathematical completion: Writing $Z _ n = o _ p(a _ n)$ via $a _ n^{-1}Z _ n = o _ p(1)$ requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all sufficiently large $n$ (cf. `hansen_2022_econometrics :: Definition (6.7 little o in probability)` and van der Vaart (1998, Lemma 2.12)); equivalently and without division, $\lim _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt \epsilon \vert a _ n\vert) = 0$ for every ${\epsilon \gt 0}$. For random vectors or matrices $Z _ n \in ℝ^k$, $Z _ n = o _ p(1)$ means $\Vert Z _ n\Vert \xrightarrow{p} 0$ (equivalently entrywise convergence in probability to ${0}$ by `Definition (7.9 vector convergence in probability)`).

**Note.** The sequence aₙ is deterministic. Section 8.14 also gives consistency of an estimator as an example. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 340-358; manuscript p. 173.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
