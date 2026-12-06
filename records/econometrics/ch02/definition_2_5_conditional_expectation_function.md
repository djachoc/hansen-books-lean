[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.5 conditional expectation function)

**Depends on:** Definition (2.2 expectation)

**Statement.**
In many cases it is convenient to simplify the notation by writing variables using single characters, typically $Y, X$, and/or $Z$. It is conventional in econometrics to denote the dependent variable (e.g. $\log(\mathit{wage}){}$) by the letter $Y$, a conditioning variable (such as *gender*) by the letter $X$, and multiple conditioning variables (such as *race*, *education* and *gender*) by the subscripted letters $X _ {1}, X _ {2}, \ldots, X _ {k}$.

Conditional expectations can be written with the generic notation

$$
    𝔼\left[Y \mid X _ {1}=x _ {1}, X _ {2}=x _ {2}, \ldots, X _ {k}=x _ {k}\right]=m\left(x _ {1}, x _ {2}, \ldots, x _ {k}\right) .
$$

We call this the **conditional expectation function** (CEF). The CEF is a function of $\left(x _ {1}, x _ {2}, \ldots, x _ {k}\right)$ as it varies with the variables. For example, the conditional expectation of $Y=\log(\mathit{wage})$ given $\left(X _ {1}, X _ {2}\right)=(\mathit{gender},\mathit{race})$ is given by the six entries of Table 2.1.

For greater compactness we typically write the conditioning variables as a vector in $ℝ^{k}$ :

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k}
    \end{array}\right) . \qquad (2.4)
$$

Given this notation, the CEF can be compactly written as

$$
    𝔼[Y \mid X=x]=m(x) .
$$

The CEF $m(x)=𝔼[Y \mid X=x]$ is a function of $x \in ℝ^{k}$. It says: "When $X$ takes the value $x$ then the average value of $Y$ is $m(x)$." Sometimes it is useful to view the CEF as a function of the random variable $X$. In this case we evaluate the function $m(x)$ at $X$, and write $m(X)$ or $𝔼[Y \mid X]$. This is random as it is a function of the random variable $X$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$ with integrable $Y \in L^{1}(ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and measurable random vector $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$, `Mathlib` defines $𝔼[Y \mid \sigma(X)]$ (`MeasureTheory.condExp`) as an integrable $\sigma(X)$-measurable random variable unique up to $ℙ$-null sets, and the Doob–Dynkin factorization theorem (`Theorem 2.13`; `hansen_2022_probabilitystatistics :: Definition (4.15 conditional expectation as a random variable)` and Kallenberg (2021, Lemma 1.14)) identifies $𝔼[Y \mid \sigma(X)] = m(X)$ $ℙ$-almost surely for a Borel-measurable function $m : ℝ^{k} \to ℝ$ unique $ℙ _ {X}$-almost everywhere. At any discrete atom $x$ with $ℙ[X = x] \gt 0$, $m(x) = 𝔼[Y\mathbb{1}\lbrace X = x\rbrace]/ℙ[X = x]$ is uniquely determined pointwise, whereas at points $x$ with $ℙ[X = x] = 0$, $m(x)$ is defined only modulo $ℙ _ {X}$-null sets.

**Note.** Section 2.5 Conditional Expectation Function. Source passage: Ch_02/Ch_02.md, lines 233-260; manuscript p. 19.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)
