[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.5 multinomial counts)

**Depends on:** Definition (3.5 multinomial trial)

**Statement.**
(2) A **multinomial** is the set of outcomes from $n$ independent single multinomial trials. It is the sum of outcomes for each category, and is thus a set $\left(X _ {1}, \ldots, X _ {K}\right)$ of random variables satisfying $\sum _ {j=1}^{K} X _ {k}=n$. The probability mass function is

$$
    \begin{aligned}
    ℙ\left[X _ {1}=x _ {1}, \ldots, X _ {K}=x _ {k} \mid n, p _ {1}, \ldots, p _ {K}\right] & =\frac{n!}{x _ {1}!\cdots x _ {K}!} p _ {1}^{x _ {1}} p _ {2}^{x _ {2}} \cdots p _ {K}^{x _ {K}} \cr
    \sum _ {j=1}^{K} x _ {k} & =n \cr
    \sum _ {j=1}^{K} p _ {j} & =1 .
    \end{aligned}
$$

**Note (printed slip).** Three subscripts are printed with a lower-case $k$: the constraint on the counts reads $\sum _ {j=1}^{K} X _ {k}=n$, the event in the mass function ends with $X _ {K}=x _ {k}$, and the constraint on its arguments reads $\sum _ {j=1}^{K} x _ {k}=n$. Read $\sum _ {j=1}^{K} X _ {j}=n$, $X _ {K}=x _ {K}$ and $\sum _ {j=1}^{K} x _ {j}=n$.

**Note (addendum).** Mathematical completion: Requires integers $K \ge 1$ and $n \ge 1$ (or $n \ge 0$), probabilities $p _ {j} \ge 0$ with $\sum _ {j=1}^{K} p _ {j} = 1$ (using $0^{0} = 1$), and count vectors $(x _ {1}, \dots, x _ {K}) \in 𝒮 _ {n,K} := \lbrace(x _ {1}, \dots, x _ {K}) \in \lbrace0, 1, \dots, n\rbrace^{K} : \sum _ {j=1}^{K} x _ {j} = n\rbrace$ (with zero mass outside $𝒮 _ {n,K}$; Johnson, Kotz, and Balakrishnan (1997, Chapter 35)). In $n$ independent trials, each ordered sequence having $x _ {j}$ outcomes in category $j$ has probability $\prod _ {j=1}^{K} p _ {j}^{x _ {j}}$, and partitioning $\lbrace1, \dots, n\rbrace$ into $K$ labeled subsets of sizes $x _ {1}, \dots, x _ {K}$ yields $\binom{n}{x _ {1}}\binom{n-x _ {1}}{x _ {2}}\cdots\binom{x _ {K}}{x _ {K}} = \frac{n!}{x _ {1}!\cdots x _ {K}!}$ such sequences; inducting on $K$ via Theorem 1.11 (summing first over $(x _ {1}, \dots, x _ {K-1}) \in 𝒮 _ {n-x _ {K}, K-1}$ at fixed $x _ {K} \in \lbrace0, \dots, n\rbrace$ to obtain $(p _ {1} + \dots + p _ {K-1})^{n-x _ {K}}$, then summing over $x _ {K}$) gives the Multinomial Theorem $\sum _ {(x _ {1},\dots,x _ {K}) \in 𝒮 _ {n,K}} \frac{n!}{x _ {1}!\cdots x _ {K}!} p _ {1}^{x _ {1}}\cdots p _ {K}^{x _ {K}} = (p _ {1} + \dots + p _ {K})^{n} = 1$. Writing $X _ {j} = \sum _ {i=1}^{n} D _ {ij}$ where $D _ {ij} \in \lbrace0, 1\rbrace$ indicates category $j$ on trial $i$ shows that $X _ {j} \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ {j})$ with $𝔼[X _ {j}] = n p _ {j}$, $\mathop{\mathrm{var}}\nolimits[X _ {j}] = np _ {j}(1-p _ {j})$, $\mathop{\mathrm{cov}}\nolimits(X _ {j}, X _ {\ell}) = n(𝔼[D _ {1j}D _ {1\ell}] - p _ {j}p _ {\ell}) = -np _ {j}p _ {\ell}$ for $j \ne \ell$ (singular covariance matrix $n(\mathop{\mathrm{diag}}\nolimits(𝒑) - 𝒑𝒑^{\prime})$ because $𝟏^{\prime}X = n$), and joint MGF $M _ {X}(t _ {1}, \dots, t _ {K}) = 𝔼[\exp(\sum _ {j=1}^{K} t _ {j}X _ {j})] = (\sum _ {j=1}^{K} p _ {j}e^{t _ {j}})^{n}$ for all $(t _ {1}, \dots, t _ {K}) \in ℝ^{K}$.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 122-130; manuscript p. 58.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1997): *Discrete Multivariate Distributions*, Wiley. · [ISBN 0-471-12844-9](https://openlibrary.org/isbn/0471128449)
