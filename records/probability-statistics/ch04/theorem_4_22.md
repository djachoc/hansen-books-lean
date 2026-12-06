[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.22

**Depends on:** Definition 4.20, Definition 4.21

**Regime.** Random m-vector with mean and covariance matrix and a q by m matrix A.

**Delivers.** Mean and covariance matrix of a linear transformation.

**Statement.**
**Theorem 4.22** If $X \in ℝ^{m}$ with $m \times 1$ expectation $\mu$ and $m \times m$ covariance matrix $\Sigma$, and $𝑨$ is $q \times m$, then $𝑨 X$ is a random vector with mean $𝑨 \mu$ and covariance matrix $𝑨 \Sigma 𝑨^{\prime}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 4.22): Assume $𝔼[\Vert X\Vert^{2}] \lt \infty$ (`Definition 4.21`) and $𝑨 \in ℝ^{q \times m}$ is deterministic (Davidson (1994, Theorem 9.18); Magnus and Neudecker (2019, Theorem 12.2)). Because $x \mapsto 𝑨x$ is continuous (hence Borel-measurable) from $ℝ^{m}$ to $ℝ^{q}$, $Y := 𝑨X$ is a random $q$-vector (`Definition 4.16`), and by `Theorem 4.19` each coordinate $Y _ {r} = \sum _ {j=1}^{m} A _ {rj}X _ {j}$ satisfies $Y _ {r}^{2} \le (\sum _ {j=1}^{m} A _ {rj}^{2})\Vert X\Vert^{2}$, giving $𝔼[\Vert Y\Vert^{2}] \le (\sum _ {r=1}^{q}\sum _ {j=1}^{m} A _ {rj}^{2})𝔼[\Vert X\Vert^{2}] \lt \infty$. By finite-sum linearity (`Theorem 2.5`), $(𝔼[𝑨X]) _ {r} = 𝔼[\sum _ {j=1}^{m} A _ {rj}X _ {j}] = \sum _ {j=1}^{m} A _ {rj}\mu _ {j} = (𝑨\mu) _ {r}$ for $r = 1, \ldots, q$, so $𝔼[𝑨X] = 𝑨\mu$ (which holds under $𝔼\Vert X\Vert \lt \infty$ alone). Then $𝑨X - 𝔼[𝑨X] = 𝑨(X - \mu)$; setting $M := (X - \mu)(X - \mu)^{\prime} \in L^{1}(\Omega; ℝ^{m \times m})$, entry $(r, s)$ of $𝑨M𝑨^{\prime}$ is $\sum _ {j=1}^{m}\sum _ {k=1}^{m} A _ {rj}M _ {jk}A _ {sk}$, so entrywise linearity gives $(\mathop{\mathrm{var}}\nolimits[𝑨X]) _ {rs} = \sum _ {j=1}^{m}\sum _ {k=1}^{m} A _ {rj}\Sigma _ {jk}A _ {sk} = (𝑨\Sigma 𝑨^{\prime}) _ {rs}$, i.e., $\mathop{\mathrm{var}}\nolimits[𝑨X] = 𝑨\Sigma 𝑨^{\prime}$ (more generally, for deterministic $b \in ℝ^{q}$, $𝔼[b + 𝑨X] = b + 𝑨\mu$ and $\mathop{\mathrm{var}}\nolimits[b + 𝑨X] = 𝑨\Sigma 𝑨^{\prime}$, with $𝑨\Sigma 𝑨^{\prime} \succ 𝟎$ whenever $\Sigma \succ 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(𝑨) = q \le m$ by Horn and Johnson (2012, Theorem 7.7.2); cf. `hansen_2022_econometrics :: Theorem 2.11` for stochastic $𝑨$).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1231-1231; manuscript p. 103.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L107-L136). Also: [`theorem_4_22_mean`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L138-L145)
