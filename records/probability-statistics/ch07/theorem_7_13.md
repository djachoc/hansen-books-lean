[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.13

**Depends on:** none

**Regime.** Independent mean-zero variables with finite second moments and positive threshold.

**Delivers.** Maximal probability bound for partial sums by the sum of second moments.

**Statement.**
**Theorem 7.13 Kolmogorov's Inequality**. If $X _ {i}$ are independent, $𝔼[X]=0$, and $𝔼\left[X^{2}\right]\lt\infty$, then for all ${\epsilon\gt0}$

$$
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\sum _ {i=1}^{j} X _ {i}\right\vert\gt\epsilon\right] \leq \epsilon^{-2} \sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] .
$$

**Proof.**
Set $S _ {i}=\sum _ {j=1}^{i} X _ {j}$. Let $A _ {i}$ be the indicator of the event that $\left\vert S _ {i}\right\vert$ is the first $\left\vert S _ {j}\right\vert$ which exceeds $\epsilon$. Formally

$$
    A _ {i}=\mathbb{1}\left\lbrace\left\vert S _ {i}\right\vert\gt\epsilon, \max _ {j\lt i}\left\vert S _ {j}\right\vert \leq \epsilon\right\rbrace . \qquad (7.13)
$$

Then

$$
    A=\sum _ {i=1}^{n} A _ {i}=\mathbb{1}\left\lbrace\max _ {i \leq n}\left\vert S _ {i}\right\vert\gt\epsilon\right\rbrace .
$$

By writing $S _ {n}=S _ {i}+\left(S _ {n}-S _ {i}\right)$ we can deduce that

$$
    \begin{aligned}
    𝔼\left[S _ {i}^{2} A _ {i}\right] & =𝔼\left[S _ {n}^{2} A _ {i}\right]-𝔼\left[\left(S _ {n}-S _ {i}\right)^{2} A _ {i}\right]-2 𝔼\left[\left(S _ {n}-S _ {i}\right) S _ {i} A _ {i}\right] \cr
    & =𝔼\left[S _ {n}^{2} A _ {i}\right]-𝔼\left[\left(S _ {n}-S _ {i}\right)^{2} A _ {i}\right] \cr
    & \leq 𝔼\left[S _ {n}^{2} A _ {i}\right] .
    \end{aligned}
$$

The first equality is algebraic. The second equality uses the fact that $\left(S _ {n}-S _ {i}\right)$ and $S _ {i} A _ {i}$ are independent and mean zero. The final inequality is the fact that $\left(S _ {n}-S _ {i}\right)^{2} A _ {i} \geq 0$. It follows that

$$
    \sum _ {i=1}^{n} 𝔼\left[S _ {i}^{2} A _ {i}\right] \leq \sum _ {i=1}^{n} 𝔼\left[S _ {n}^{2} A _ {i}\right]=𝔼\left[S _ {n}^{2} A\right] \leq 𝔼\left[S _ {n}^{2}\right].
$$

Similarly to the proof of Markov's inequality and using the above deduction

$$
    \epsilon^{2} ℙ\left[\max _ {1 \leq j \leq n}\left\vert\sum _ {i=1}^{j} X _ {i}\right\vert\gt\epsilon\right]=\epsilon^{2} 𝔼[A]=\sum _ {i=1}^{n} 𝔼\left[\epsilon^{2} A _ {i}\right] \leq \sum _ {i=1}^{n} 𝔼\left[S _ {i}^{2} A _ {i}\right] \leq 𝔼\left[S _ {n}^{2}\right]=\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] .
$$

The final equality uses the fact that $S _ {n}$ is the sum of independent mean zero random variables.

**Note (addendum).** Mathematical completion: Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are *mutually* independent (not necessarily identically distributed) Borel-measurable real random variables satisfying $𝔼[X _ {i}] = 0$ and $𝔼[X _ {i}^{2}] \lt \infty$ for every $i \in \lbrace1, \dots, n\rbrace$ (the statement omits the subscript $i$ on $𝔼[X] = 0$ and $𝔼[X^{2}] \lt \infty$, while the right-hand side sums $𝔼[X _ {i}^{2}]$; companion `hansen_2022_econometrics :: Result (Kolmogorov's Inequality B.51)`). In the proof, three details ensure rigor: (1) at $i = 1$ in (7.13), adopt $S _ {0} = 0$ (empty maximum equal to ${0 \le \epsilon}$) so $A _ {1} = \mathbb{1}\lbrace\vert S _ {1}\vert \gt \epsilon\rbrace$, making the first-passage events $\lbrace A _ {i} = 1\rbrace$ ($i = 1, \dots, n$) pairwise disjoint with $\sum _ {i=1}^{n} A _ {i} = A \in \lbrace0, 1\rbrace$; (2) $X _ {1}, \dots, X _ {n} \in L^{2}(ℙ)$ implies $S _ {i}, S _ {n} \in L^{2}(ℙ)$ and $0 \le A _ {i} \le 1$, so all expectations in the expansion of $𝔼[S _ {n}^{2}A _ {i}]$ are finite; and (3) in the cross-term step $𝔼[(S _ {n} - S _ {i})S _ {i}A _ {i}] = 0$, $S _ {i}A _ {i}$ need *not* have mean zero as printed (for $n = 1$, $\epsilon = 1$, and $ℙ[X _ {1} = 2] = 1/3$, $ℙ[X _ {1} = -1] = 2/3$, we have $𝔼[X _ {1}] = 0$ while $𝔼[S _ {1}A _ {1}] = 2/3 \ne 0$); rather, $S _ {i}A _ {i}$ is $\sigma(X _ {1}, \dots, X _ {i})$-measurable and $S _ {n} - S _ {i} = \sum _ {k=i+1}^{n} X _ {k}$ (${0}$ at $i = n$) is $\sigma(X _ {i+1}, \dots, X _ {n})$-measurable, so mutual independence (`Theorem 4.5`; Bass (2024, Theorem 21.10)) gives $𝔼[(S _ {n} - S _ {i})S _ {i}A _ {i}] = 𝔼[S _ {n} - S _ {i}]\thinspace 𝔼[S _ {i}A _ {i}] = 0 \cdot 𝔼[S _ {i}A _ {i}] = 0$ using $𝔼[S _ {n} - S _ {i}] = 0$ alone. More generally, Doob's submartingale maximal inequality (Bass (2024, Theorem 21.26); Davidson (1994, Theorem 15.14); Hall and Heyde (1980, Theorem 2.1)) extends the bound to square-integrable martingales $(S _ {j}, ℱ _ {j}) _ {j=1}^{n}$ via $S _ {j}^{2}$ being a nonnegative submartingale, while Etemadi's inequality (Billingsley (1999, Theorem M19)) controls $\max _ {j \le n}\vert S _ {j}\vert$ for independent summands without moment assumptions.

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 445-449; proof lines 568-602; manuscript p. 160.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (5) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L516-L567). Also: [`theorem_7_13_Icc`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L505-L514), [`theorem_7_13`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L492-L503)
