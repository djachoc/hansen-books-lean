[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition 1.2

**Depends on:** Definition (1.3 observation indices), Definition 1.1, Definition (1.5 independently distributed observations), Definition (1.5 identically distributed observations)

**Statement.**
**Definition 1.2** The variables $\left(Y _ {i}, X _ {i}\right)$ are a **random sample** if they are mutually independent and identically distributed (i.i.d.) across $i=1, \ldots, n$.

**Note (addendum).** Mathematical completion: Formally, for $n \ge 1$, measurable random vectors $W _ {i} = (Y _ {i}, X _ {i}) : (\Omega, ℱ, ℙ) \to (ℝ^{1+k}, ℬ(ℝ^{1+k}))$ ($i = 1, \dots, n$) form a random sample with common marginal distribution $F$ (`hansen_2022_probabilitystatistics :: Definition 6.1` and `hansen_2022_probabilitystatistics :: Definition 6.2`) if and only if the joint pushforward law of $(W _ {1}, \dots, W _ {n})$ on $(ℝ^{1+k})^{n}$ equals the $n$-fold product measure $\mu _ {F}^{\otimes n}$, i.e., $ℙ(\bigcap _ {i=1}^{n}\lbrace W _ {i} \in B _ {i}\rbrace) = \prod _ {i=1}^{n}\mu _ {F}(B _ {i})$ for all $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{1+k})$, equivalently $ℙ(\bigcap _ {i=1}^{n}\lbrace Y _ {i} \le y _ {i}, X _ {i} \le x _ {i}\rbrace) = \prod _ {i=1}^{n} F(y _ {i}, x _ {i})$ for all $(y _ {i}, x _ {i}) \in ℝ \times ℝ^{k}$ (when $n = 1$, mutual independence holds vacuously). To embed finite random samples of all sizes $n \ge 1$ on a single probability space $(\Omega, ℱ, ℙ)$ for large-sample ($n \to \infty$) theory—including almost-sure convergence—the Ionescu-Tulcea / Kolmogorov Extension Theorem guarantees existence of the infinite product probability space $((ℝ^{1+k})^{ℕ}, ℬ(ℝ^{1+k})^{\otimes ℕ}, \mu _ {F}^{\otimes ℕ})$ for any Borel probability measure $\mu _ {F}$ on the standard Borel space $ℝ^{1+k}$ (Bass (2024)).

**Note.** The boxed definition explicitly requires mutual independence across the complete sample. Section 1.5 Standard Data Structures. Source passage: Ch_01/Ch_01.md, lines 107-107; manuscript p. 5.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
