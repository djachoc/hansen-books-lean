[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.17

**Depends on:** Definition 4.16, Definition (4.18 componentwise vector events)

**Statement.**
**Definition 4.17** The **joint distribution function** is $F(x)=ℙ[X \leq x]=ℙ\left[X _ {1} \leq x _ {1}, \ldots, X _ {m} \leq x _ {m}\right]$.

**Note (addendum).** Mathematical completion: A function $F : ℝ^{m} \to [0, 1]$ is the joint CDF of a random vector $X \in ℝ^{m}$ (Davidson (1994, Section 8.4), Magnus and Neudecker (2019, Section 12.2)) if and only if it is right-continuous in each coordinate, satisfies $\lim _ {x _ {j} \to -\infty} F(x) = 0$ for every $j \in \lbrace1, \ldots, m\rbrace$ and $\lim _ {\min _ {1 \le j \le m} x _ {j} \to +\infty} F(x) = 1$, and is $m$-increasing: for every half-open box $(a, b] = \prod _ {j=1}^{m}(a _ {j}, b _ {j}]$ with $a \le b$ componentwise, $\Delta _ {(a, b]}F := \sum _ {\varepsilon \in \lbrace0, 1\rbrace^{m}} (-1)^{m - \sum _ {j=1}^{m} \varepsilon _ {j}} F(\varepsilon _ {1}b _ {1} + (1 - \varepsilon _ {1})a _ {1}, \ldots, \varepsilon _ {m}b _ {m} + (1 - \varepsilon _ {m})a _ {m}) = ℙ[a \lt X \le b] \ge 0$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1171-1171; manuscript p. 102.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
