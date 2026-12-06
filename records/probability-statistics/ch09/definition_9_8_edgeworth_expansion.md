[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.8 Edgeworth expansion)

**Depends on:** none

**Statement.**
The central limit theorem shows that normalized estimators are approximately normally distributed if the sample size $n$ is sufficiently large. In practice how good is this approximation? One way to measure the discrepancy between the actual distribution and the asymptotic distribution is by **higher-order expansions**. Higher-order expansions of the distribution function are known as **Edgeworth expansions**.

An Edgeworth expansion is a series representation for $G _ {n}(x)$ expressed as powers of $n^{-1 / 2}$.

**Note (addendum).** Mathematical completion: Formally, an Edgeworth 'series representation' is a finite-order *uniform asymptotic expansion* as $n \to \infty$ at fixed $k \ge 1$, $\lim _ {n \to \infty} n^{k/2}\sup _ {x \in ℝ} \vert G _ {n}(x) - \Phi(x) - \sum _ {j=1}^{k} n^{-j/2}p _ {j}(x)\phi(x)\vert = 0$ (Hall (1992, Section 2.2); cf. `hansen_2022_econometrics :: Definition (7.19 Edgeworth expansion)`), rather than a convergent infinite power series as $k \to \infty$ at fixed $n$: as shown by Cramér (1928) and recounted in Hall (1992, Section 2.2), infinite-series convergence requires severe tail decay of the type $𝔼[\exp(\frac{1}{4}Y^{2})] \lt \infty$, failing even for standardized $\mathrm{Exp}(1)$ summands. Furthermore, as proved in Bobkov, Chistyakov, and Götze (2023, Definition 4.7.2) and Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.3), the $k$-term Edgeworth approximant is the distribution function of a smooth *signed* measure of total mass ${1}$ matching the moments of $Z _ {n}$ up to order $k + 1$, whose density can take negative values in the tails at finite $n$ so it need not be nondecreasing or lie everywhere in $[0, 1]$.

**Note.** In Section 9.8, G_n denotes the CDF of the normalized sample mean for a random sample. The expansion uses powers of the inverse square root of the sample size. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 243-243, 246-246; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Cramér, Harald (1928): “On the composition of elementary errors,” *Skandinavisk Aktuarietidskrift*, 11, 13-74 and 141-180. · [DOI 10.1080/03461238.1928.10416862](https://doi.org/10.1080/03461238.1928.10416862) · [DOI 10.1080/03461238.1928.10416872](https://doi.org/10.1080/03461238.1928.10416872) (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
