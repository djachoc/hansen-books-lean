[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 boundedness in probability)

**Depends on:** none

**Statement.**
Similarly, the notation $Z _ {n}=O _ {p}(1)$ ("big oh-P-one") means that $Z _ {n}$ is bounded in probability. Precisely, for any ${\epsilon\gt0}$ there is a constant $M _ {\epsilon}\lt\infty$ such that

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}\right\vert\gt M _ {\epsilon}\right] \leq \epsilon .
$$

Furthermore, we write

$$
    Z _ {n}=O _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Writing $Z _ n = O _ p(a _ n)$ via $a _ n^{-1}Z _ n = O _ p(1)$ requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all sufficiently large $n$ (or, without division, $\forall \epsilon \gt 0,\thinspace \exists M _ \epsilon \lt \infty,\thinspace \limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt M _ \epsilon \vert a _ n\vert) \le \epsilon$), and for random vectors or matrices $Z _ n \in ℝ^k$ (as in (8.8) where $\widehat{\beta} \in ℝ^k$) $\vert Z _ n\vert$ is replaced by the Euclidean/Frobenius norm $\Vert Z _ n\Vert$ (cf. `hansen_2022_econometrics :: Definition (6.7 big O in probability)`). When every $Z _ n$ is a finite $ℝ^k$-valued random vector ($ℙ(\Vert Z _ n\Vert \lt \infty) = 1$ for all $n \ge 1$), the chapter's asymptotic $\limsup _ {n \to \infty}$ definition is equivalent to uniform tightness of the laws $\lbrace ℙ _ n \circ Z _ n^{-1}\rbrace _ {n \ge 1}$ on $(ℝ^k, ℬ(ℝ^k))$ (since closed balls $\lbrace z \in ℝ^k : \Vert z\Vert \le M\rbrace$ are compact by Heine–Borel; van der Vaart (1998, Theorem 2.4) and Billingsley (1999, Theorem 5.1)), namely $\forall \epsilon \gt 0,\thinspace \exists M _ \epsilon^{\ast} \lt \infty,\thinspace \sup _ {n \ge 1}ℙ(\Vert Z _ n\Vert \gt M _ \epsilon^{\ast}) \le \epsilon$: choosing $M _ {\epsilon/2}$ so $\limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt M _ {\epsilon/2}) \le \epsilon/2 \lt \epsilon$ yields $N _ \epsilon \ge 1$ with $ℙ(\Vert Z _ n\Vert \gt M _ {\epsilon/2}) \le \epsilon$ for all $n \ge N _ \epsilon$, and for each $1 \le n \lt N _ \epsilon$, continuity of probability from above ($\lim _ {M \to \infty}ℙ(\Vert Z _ n\Vert \gt M) = 0$) furnishes $M _ n \lt \infty$ with $ℙ(\Vert Z _ n\Vert \gt M _ n) \le \epsilon$, so $M _ \epsilon^{\ast} := \max(M _ {\epsilon/2}, M _ 1, \dots, M _ {N _ \epsilon - 1}) \lt \infty$ works uniformly for all $n \ge 1$.

**Note.** As at the start of the stochastic definitions in Section 8.14, Zₙ is random and the norming sequence aₙ is deterministic. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 360-372; manuscript p. 173-174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
