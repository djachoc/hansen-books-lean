[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.9 quantiles and percentiles)

**Depends on:** Definition 2.7, Definition 2.8

**Statement.**
For a continuous distribution $F(x)$ the **quantiles** $q(\alpha)$ are defined as the solutions to the function

$$
    \alpha=F(q(\alpha)) .
$$

Effectively they are the inverse of $F(x)$, thus

$$
    q(\alpha)=F^{-1}(\alpha) .
$$

The quantile function $q(\alpha)$ is a function from $[0,1]$ to the range of $X$.

Expressed as percentages, $100 \times q(\alpha)$ are called the **percentiles** of the distribution. For example, the $95^{t h}$ percentile equals the 0.95 quantile.

Some quantiles have special names. The **median** of the distribution is the 0.5 quantile. The **quartiles** are the 0.25, 0.50, and 0.75 quantiles. The later are called the quartiles as they divide the population into four equal groups. The **quintiles** are the 0.2, 0.4, 0.6, and 0.8 quantiles. The **deciles** are the 0.1, 0.2, ..., 0.9 quantiles.

**Note (printed slip).** The text says that 100 × q(α) are called the percentiles. Read: q(α) is the (100α)th percentile. The factor 100 applies to the probability α, not to the quantile, as the next sentence shows (the 95th percentile equals the 0.95 quantile).

**Note (addendum).** Mathematical completion: Even when $F$ is continuous, the equation $\alpha = F(x)$ defines a unique inverse $q(\alpha) = F^{-1}(\alpha)$ on $(0, 1)$ only if $F$ is *strictly increasing* on $\lbrace x \in ℝ : 0 \lt F(x) \lt 1\rbrace$ (flat plateaus where $F(x) = \alpha$ produce a closed quantile interval $[q _ {L}(\alpha), q _ {U}(\alpha)]$, `Definition (11.13 quantile interval)`), and at the boundary levels ${\alpha \in \lbrace0, 1\rbrace}$, $F(x) = \alpha$ need not have any finite solution in $ℝ$ when $X$ has unbounded support (e.g., for $X \sim \mathrm{N}(0, 1)$, $0 \lt F(x) \lt 1$ for all $x \in ℝ$, so $q : (0, 1) \to ℝ$). For an *arbitrary* CDF $F$ (continuous, discrete, or with flat segments; Definition 11.2) and $\alpha \in (0, 1)$, the canonical lower quantile function is the generalized inverse $q(\alpha) = F^{-1}(\alpha) := \inf\lbrace x \in ℝ : F(x) \ge \alpha\rbrace \in ℝ$ (nonempty and bounded below by parts 2–3 of Theorem 2.2; see Bass (2024, Proposition 21.2), Davidson (1994, Theorem 8.5), and van der Vaart (1998, Lemma 21.1)). By monotonicity and right-continuity of $F$ (parts 1 and 4 of Theorem 2.2), this infimum is attained ($F(q(\alpha)) \ge \alpha$, because for $x _ {n} \downarrow q(\alpha)$ with $F(x _ {n}) \ge \alpha$, right-continuity gives $F(q(\alpha)) = \lim _ {n\to\infty}F(x _ {n}) \ge \alpha$) and satisfies the Galois connection $F^{-1}(\alpha) \le x \iff \alpha \le F(x)$ for all $\alpha \in (0, 1)$ and $x \in ℝ$. Consequently, $q : (0, 1) \to ℝ$ is non-decreasing and left-continuous, satisfies monotone equivariance (`Result (11.13 quantile equivariance)`), and if $U \sim U[0, 1]$ then $ℙ[F^{-1}(U) \le x] = ℙ[U \le F(x)] = F(x)$ for all $x \in ℝ$, so the Skorokhod quantile representation $F^{-1}(U) \sim F$ (Bass (2024, Proposition 21.2)) holds for every distribution $F$ without requiring continuity or invertibility; compare companion `hansen_2022_econometrics :: Definition (2.2 quantiles and percentiles)`, `hansen_2022_econometrics :: Definition (2.2 median)`, `hansen_2022_econometrics :: Definition (24.4 quantile and quantile operator)`, `hansen_2022_econometrics :: Result (24.4 monotone equivariance of conditional quantiles)`, and `hansen_2022_econometrics :: Theorem 24.2`.

**Note.** Section 2.9 Quantiles. Source passage: Ch_02/Ch_02.md, lines 297-313; manuscript p. 31.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
