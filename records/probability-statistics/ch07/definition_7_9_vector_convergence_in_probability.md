[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition (7.9 vector convergence in probability)

**Depends on:** Definition 7.2, Definition (7.9 vector sample mean)

**Statement.**
Convergence in probability of a vector is defined as convergence in probability of all elements in the vector. Thus $\bar{X} _ {n} \xrightarrow[p]{ } \mu$ if and only if $\bar{X} _ {n, j} \xrightarrow[p]{ } \mu _ {j}$ for $j=1, \ldots, m$.

**Note (addendum).** Mathematical completion: For any sequence of Borel-measurable random vectors $Z _ {n} = (Z _ {n,1}, \dots, Z _ {n,m})^{\prime} \in ℝ^{m}$ and $c = (c _ {1}, \dots, c _ {m})^{\prime} \in ℝ^{m}$ (or random limit $Z \in ℝ^{m}$ on a common probability space) with fixed finite dimension $m \ge 1$, componentwise convergence $Z _ {n,j} \xrightarrow{p} c _ {j}$ for all $j = 1, \dots, m$ is equivalent to Euclidean-norm convergence $\lim _ {n \to \infty} ℙ[\Vert Z _ {n} - c\Vert \gt \delta] = 0$ for all ${\delta \gt 0}$ (used in the proof of `Theorem 7.7`; Davidson (1994, Lemma 18.7); van der Vaart (1998, Theorem 2.7); companion `hansen_2022_econometrics :: Definition 6.1` and `hansen_2022_econometrics :: Result (6.2 componentwise convergence in probability)`): since $\vert Z _ {n,j} - c _ {j}\vert \le \Vert Z _ {n} - c\Vert$, we have $ℙ[\vert Z _ {n,j} - c _ {j}\vert \gt \delta] \le ℙ[\Vert Z _ {n} - c\Vert \gt \delta]$, while $\lbrace\Vert Z _ {n} - c\Vert \gt \delta\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert Z _ {n,j} - c _ {j}\vert \gt \delta / \sqrt{m}\rbrace$ gives $ℙ[\Vert Z _ {n} - c\Vert \gt \delta] \le \sum _ {j=1}^{m} ℙ[\vert Z _ {n,j} - c _ {j}\vert \gt \delta / \sqrt{m}] \to 0$ by finite subadditivity (requiring fixed $m$: for growing $m _ {n} = n$, $Z _ {n} = n^{-1/2}(1, \dots, 1)^{\prime} \in ℝ^{n}$ vanishes coordinatewise while $\Vert Z _ {n}\Vert = 1$).

**Note.** Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 257-257; manuscript p. 155.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
