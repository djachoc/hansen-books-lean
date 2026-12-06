[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.2 uniform metric)

**Depends on:** none

**Statement.**
To do so we need to define the asymptotic distribution of a random function. The primary tool is the functional central limit theorem (FCLT) which is a component of empirical process theory (Chapter 18 of *Probability and Statistics for Economists*). It turns out that the FCLT depends on how we measure the difference between two functions. The most commonly used measure is the **uniform metric**. On the space of functions from $[0,1]$ to $ℝ^{m}$ it is

$$
    \rho\left(\nu _ {1}, \nu _ {2}\right)=\sup _ {0 \leq r \leq 1}\left\Vert\nu _ {1}(r)-\nu _ {2}(r)\right\Vert .
$$

**Note (addendum).** Mathematical completion: On the Banach space $\ell^{\infty}([0, 1]; ℝ^{m}) := \lbrace\nu : [0, 1] \to ℝ^{m} \mid \sup _ {0 \le r \le 1}\Vert\nu(r)\Vert \lt \infty\rbrace$ (where $\Vert\cdot\Vert$ is the Euclidean norm on $ℝ^{m}$), $\rho(\nu _ {1}, \nu _ {2}) = \sup _ {0 \le r \le 1}\Vert\nu _ {1}(r) - \nu _ {2}(r)\Vert$ is a complete metric, and $C([0, 1]; ℝ^{m})$ is a closed separable Banach subspace. However, the càdlàg space $D([0, 1]; ℝ^{m})$ is non-separable under $\rho$ ($\rho(\mathbb{1} _ {[u, 1]}, \mathbb{1} _ {[v, 1]}) = 1$ for $u \ne v$ in $(0, 1){}$), so the uniform Borel $\sigma$-algebra on $D([0, 1]; ℝ^{m})$ is too large for $S _ {n}$ to be Borel measurable (Billingsley (1999, Section 15)). Formalization in Lean 4 therefore equips $\ell^{\infty}([0, 1]; ℝ^{m})$ with Hoffmann–Jørgensen outer-expectation weak convergence (`hansen_2022_probabilitystatistics :: Definition 18.6`)—or equivalently equips $D([0, 1]; ℝ^{m})$ with Skorokhod's separable $J _ {1}$ metric, which coincides with $\rho$-weak convergence whenever the limit process lies in $C([0, 1]; ℝ^{m})$ a.s. (cf. Billingsley (1999, Theorem 13.4) and Davidson (1994, Theorem 28.4)).

**Note.** Defines the supremum (uniform) metric $\rho(\nu _ 1, \nu _ 2) = \sup _ {0 \leq r \leq 1} \Vert\nu _ 1(r) - \nu _ 2(r)\Vert$ on the space of functions from $[0, 1]$ to $ℝ^m$, with respect to which functional weak convergence and continuity in the continuous mapping theorem are defined. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 35-39; manuscript p. 550.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
