[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.9 normal reference bandwidth)

**Depends on:** Theorem 17.3, Definition (17.7 roughness of the second derivative), Theorem 17.5, Definition (17.3 common normalized kernels)

**Regime.** Normal reference density with scale σ and a normalized second-order kernel.

**Delivers.** Normal-reference bandwidth and the value of its multiplicative constant for the Gaussian kernel.

**Statement.**
A simple bandwidth selection rule proposed by Silverman (1986) has come to be known as the **reference bandwidth** or **Silverman's Rule-of-Thumb**. It uses the bandwidth (17.11) calculate under the simplifying assumption that the true density $f(x)$ is normal, with a few variations. The rule produces a reasonable bandwidth for many estimation contexts.

The Silverman rule is

$$
    h _ {r}=\sigma C _ {K} n^{-1 / 5} \qquad (17.12)
$$

where $\sigma$ is the standard deviation of the distribution of $X$ and

$$
    C _ {K}=\left(\frac{8 \sqrt{\pi} R _ {K}}{3}\right)^{1 / 5} .
$$

The constant $C _ {K}$ is determined by the kernel. Its values are recorded in Table 17.1.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Proof.**
The Silverman rule is simple to derive. Using change-of-variables you can calculate that when $f(x)=\sigma^{-1} \phi(x / \sigma)$ then $R\left(f^{\prime \prime}\right)=\sigma^{-5} R\left(\phi^{\prime \prime}\right)$. A technical calculation (see Theorem 17.5 below) shows that $R\left(\phi^{\prime \prime}\right)=3 / 8 \sqrt{\pi}$. Together we obtain the reference estimate $R\left(f^{\prime \prime}\right)=\sigma^{-5} 3 / 8 \sqrt{\pi}$. Inserted into (17.11) we obtain (17.12).

For the Gaussian kernel $R _ {K}=1 / 2 \sqrt{\pi}$ so the constant $C _ {K}$ is

$$
    C _ {K}=\left(\frac{8 \sqrt{\pi}}{3} \frac{1}{2 \sqrt{\pi}}\right)^{1 / 5}=\left(\frac{4}{3}\right)^{1 / 5} \simeq 1.059 . \qquad (17.13)
$$

Thus the Silverman rule (17.12) is often written as

$$
    h _ {r}=\sigma 1.06 n^{-1 / 5} . \qquad (17.14)
$$

**Note (addendum).** Mathematical completion: Assumes ${0 \lt \sigma \lt \infty}$ and a normalized second-order kernel satisfying `Definition 17.1` and `Definition 17.2` (cf. Silverman (1986, Section 3.4.2), Li and Racine (2007, Section 1.7), and companion `hansen_2022_econometrics :: Definition (19.9 Rule-of-Thumb bandwidth)`). More generally, for any normal density $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$ (`Definition 5.2`) with arbitrary mean $\mu \in ℝ$ and standard deviation ${\sigma \gt 0}$, differentiating twice via `Theorem A.9` yields $f''(x) = \sigma^{-3}\phi''((x - \mu)/\sigma)$, and the location-scale change of variables $z = (x - \mu)/\sigma$ ($dx = \sigma\thinspace dz$) gives $R(f'') = \int _ {-\infty}^\infty \sigma^{-6}(\phi''((x - \mu)/\sigma))^2\thinspace dx = \sigma^{-5}\int _ {-\infty}^\infty (\phi''(z))^2\thinspace dz = \sigma^{-5} R(\phi'')$. Applying `Theorem 17.5` at $m = 2$ ($\mu _ 4 = 3!! = 3$) gives $R(\phi'') = \frac{3}{8\sqrt{\pi}}$, and inserting $R(f'') = \frac{3}{8\sqrt{\pi}}\sigma^{-5}$ into (17.11) yields $h _ r = \sigma(8\sqrt{\pi} R _ K / 3)^{1/5} n^{-1/5}$ (for Gaussian $K = \phi$, $C _ \phi = (4/3)^{1/5} \approx 1.05922$; on the unnormalized $[-1, 1]$ kernel scale of `Definition 17.2`, $C _ {K _ 0} = (8\sqrt{\pi}R _ {K _ 0}/(3\mu _ 2(K _ 0)^2))^{1/5}$, e.g. $C _ {K _ 0} = (40\sqrt{\pi})^{1/5} \approx 2.3449$ for $[-1, 1]$ Epanechnikov). Why (17.14) tends to oversmooth non-normal skewed or multimodal densities follows from curvature bounds: among smooth densities with fixed variance $\sigma^2$, multimodal and heavy-tailed densities exhibit substantially larger $R(f'')$ than $\frac{3}{8\sqrt{\pi}}\sigma^{-5} \approx 0.2116\sigma^{-5}$ (compare Terrell (1990), who establishes the universal lower bound $R(f'') \ge \frac{35}{243}\sigma^{-5} \approx 0.1440\sigma^{-5}$ while skewness and multimodality drive $R(f'') \gg 0.2116\sigma^{-5}$ and hence $h _ 0 \ll h _ r$).

**Note.** The text immediately after (17.12) rescales the normal density, inserts the derivative roughness from Theorem 17.5 and specializes to the Gaussian kernel. Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 350-364; proof lines 366-378; manuscript p. 346.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201) (4) Terrell, George R. (1990): “The maximal smoothing principle in density estimation,” *Journal of the American Statistical Association*, 85, 470-477. · [DOI 10.1080/01621459.1990.10476223](https://doi.org/10.1080/01621459.1990.10476223)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L425-L459)
