[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.10

**Depends on:** Theorem 9.2, Theorem 9.6, Theorem 9.9, Theorem 8.6, Theorem 2.11, Theorem 4.16, hansen_2022_econometrics :: Result (Rosenthal's Inequality B.50)

**Regime.** Independent heterogeneous array with converging average variance and a uniform absolute moment of order r > 2. Inherited: Theorem 9.2.

**Delivers.** Convergence of absolute moments of each order 0 < s < r to the corresponding normal moment.

**Statement.**
**Theorem 9.10** If $X _ {n i}$ satisfies the conditions of Theorem 9.2, and $\sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{r}\lt\infty$ for some $r\gt2$, then for any $0\lt s\lt r, 𝔼\left\vert Z _ {n}\right\vert^{s} \longrightarrow 𝔼\vert Z\vert^{s}$ where $Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$.

**Proof.**
Theorem 9.2 establishes $Z _ {n} \xrightarrow[d]{ } Z$ and the CMT establishes $Z _ {n}^{s} \xrightarrow[d]{ } Z^{s}$. We now establish that $Z _ {n}^{s}$ is uniformly integrable. By Lyapunov's inequality (Theorem 2.11), Minkowski's inequality (Theorem 4.16), and $\sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{r}=B\lt\infty$,

$$
    \left(𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{1 / 2} \leq\left(𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right)^{1 / r} \leq 2\left(𝔼\left\vert X _ {n i}\right\vert^{r}\right)^{1 / r} \leq 2 B^{1 / r} . \qquad (9.17)
$$

The Rosenthal inequality (see *Econometrics*, Appendix B) establishes that there is a constant $R _ {r}\lt\infty$ such that

$$
    𝔼\left\vert\sum _ {i=1}^{n}\left(X _ {n i}-𝔼\left[X _ {n i}\right]\right)\right\vert^{r} \leq R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right\rbrace
$$

Therefore

$$
    \begin{aligned}
    𝔼\left\vert Z _ {n}\right\vert^{r} & =\frac{1}{n^{r / 2}} 𝔼\left(\left\vert\sum _ {i=1}^{n}\left(X _ {n i}-𝔼\left[X _ {n i}\right]\right)\right\vert^{r}\right) \cr
    & \leq \frac{1}{n^{r / 2}} R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right\rbrace \cr
    & \leq \frac{1}{n^{r / 2}} R _ {r}\left\lbrace\left(n 4 B^{2 / r}\right)^{r / 2}+n 2^{r} B\right\rbrace \cr
    & \leq 2^{r+1} R _ {r} B .
    \end{aligned}
$$

The second inequality is (9.17). This shows that $𝔼\left\vert Z _ {n}\right\vert^{r}$ is uniformly bounded so $\left\vert Z _ {n}\right\vert^{s}$ is uniformly integrable for any $s\lt r$ by Theorem 9.6. Since $\left\vert Z _ {n}\right\vert^{s} \xrightarrow[d]{ }\left\vert Z _ {n}\right\vert^{s}$ and $\left\vert Z _ {n}\right\vert^{s}$ is uniformly integrable, by Theorem 9.9 we conclude that $𝔼\left\vert Z _ {n}\right\vert^{s} \rightarrow 𝔼\vert Z\vert^{s}$ as stated.

**Note (printed slip).** In the proof, the opening sentences print $Z _ n^s \xrightarrow{d} Z^s$ and $\text{"}Z _ n^s$ is uniformly integrable" without absolute values; since $0 \lt s \lt r$ need not be an integer and $Z _ n, Z$ take negative values, read $\vert Z _ n\vert^s \xrightarrow{d} \vert Z\vert^s$ and $\text{"}\vert Z _ n\vert^s$ is uniformly integrable".

**Note (printed slip).** In the last sentence the weak limit repeats $\vert Z _ n\vert^s$. The limit variable in the conclusion is $\vert Z\vert^s$.

**Note (addendum).** Mathematical completion (derivation of Rosenthal's inequality, proof typos, and moment limit): Here $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - 𝔼[\bar{X} _ {n}])$ for row-wise mutually independent $X _ {n1}, \dots, X _ {nn}$ satisfying (9.5) and $\sup _ {n,i} 𝔼\vert X _ {ni}\vert^{r} =: B \lt \infty$ with $r \gt 2$ (which already implies (9.3) in Theorem 9.2 at $\delta = r - 2 \gt 0$). Note two minor typos in the printed proof: line 619 writes $Z _ {n}^{s} \xrightarrow{d} Z^{s}$ without absolute-value bars (undefined on $\lbrace Z _ {n} \lt 0\rbrace$ for non-integer $s \gt 0$), and line 642 writes $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z _ {n}\vert^{s}$ instead of $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z\vert^{s}$. (1) *Self-contained derivation of Rosenthal's inequality* (Bobkov, Chistyakov, and Götze (2023, Proposition 4.3.1); cf. Boucheron, Lugosi, and Massart (2013, Theorem 15.10), Boucheron, Lugosi, and Massart (2013, Theorem 15.11), `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`, `hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`, `hansen_2022_econometrics :: Result (Marcinkiewicz-Zygmund Inequality B.47)`, and `hansen_2022_econometrics :: Result (Rosenthal's Inequality B.50)`): Let $U _ {n i} := X _ {n i} - 𝔼[X _ {n i}]$ ($1 \le i \le n$), which are independent and zero-mean with $\Vert U _ {ni}\Vert _ {L^{r}} \le \Vert X _ {ni}\Vert _ {L^{r}} + \vert 𝔼[X _ {ni}]\vert \le 2B^{1/r}$ by Theorem 4.16 and Theorem 2.11 (establishing (9.17)). Introducing an independent copy $(U _ {n1}', \dots, U _ {nn}')$ and independent Rademacher signs $\varepsilon _ {1}, \dots, \varepsilon _ {n} \in \lbrace-1, 1\rbrace$, Jensen's symmetrization inequality (Theorem 2.9; `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`) and Fubini's theorem (Theorem A.23) give $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le 𝔼\vert\sum _ {i=1}^{n} \varepsilon _ {i}(U _ {ni} - U _ {ni}')\vert^{r} \le 2^{r}𝔼\vert\sum _ {i=1}^{n} \varepsilon _ {i}U _ {ni}\vert^{r}$, and Khintchine's inequality (`hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`) yields the Marcinkiewicz-Zygmund bound $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le 2^{r}B _ {r}𝔼[(\sum _ {i=1}^{n} U _ {ni}^{2})^{r/2}]$ (`hansen_2022_econometrics :: Result (Marcinkiewicz-Zygmund Inequality B.47)`). Setting $q := r/2 \gt 1$ and centering $V _ {ni} := U _ {ni}^{2} \ge 0$, applying von Bahr-Esseen (Davidson (1994, Theorem 15.17)) when $1 \lt q \le 2$ or dyadic induction via Marcinkiewicz-Zygmund on $V _ {n i} - 𝔼[V _ {n i}]$ when $q \gt 2$ (or the direct recursion of Bobkov, Chistyakov, and Götze (2023, Proposition 4.3.1) giving $R _ {r} \lt r!$) proves $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le R _ {r}\lbrace(\sum _ {i=1}^{n} 𝔼[U _ {ni}^{2}])^{r/2} + \sum _ {i=1}^{n} 𝔼\vert U _ {ni}\vert^{r}\rbrace$. (2) *Uniform integrability and limit*: Thus $𝔼\vert Z _ {n}\vert^{r} \le 2^{r}R _ {r}B(1 + n^{1-r/2}) \le 2^{r+1}R _ {r}B \lt \infty$ since $1 - r/2 \lt 0$. For $0 \lt s \lt r$, continuity of $x \mapsto \vert x\vert^{s}$ gives $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z\vert^{s}$ (Theorem 9.2 and Theorem 8.6), and applying Theorem 9.6 to $W _ {n} := \vert Z _ {n}\vert^{s}$ at exponent $p := r/s \gt 1$ ($\sup _ {n} 𝔼\vert W _ {n}\vert^{p} = \sup _ {n} 𝔼\vert Z _ {n}\vert^{r} \le 2^{r+1}R _ {r}B$) yields uniform integrability of $\lbrace\vert Z _ {n}\vert^{s}\rbrace$ and hence $𝔼\vert Z _ {n}\vert^{s} \to 𝔼\vert Z\vert^{s} = \sigma^{s}2^{s/2}\pi^{-1/2}\Gamma(\frac{s+1}{2})$ by Theorem 9.9 and Theorem 5.4 (likewise $𝔼[Z _ {n}^{k}] \to 𝔼[Z^{k}]$ for integers $1 \le k \lt r$).

**Note.** The preceding paragraph in Section 9.7 defines Z_n as the sample mean minus its expectation, scaled by the square root of n. The limiting variance comes from (9.5) in Theorem 9.2. Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 239-239; proof lines 619-642; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1963-L2173). Also: [`theorem_9_10_integer_moments`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2523-L2585)
