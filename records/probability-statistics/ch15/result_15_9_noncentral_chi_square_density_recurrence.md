[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Result (15.9 noncentral chi-square density recurrence)

**Depends on:** none

**Regime.** Noncentral chi-square density at positive x with K degrees of freedom and noncentrality λ.

**Delivers.** A recurrence expressing the density through the densities with K+2 and K+4 degrees of freedom.

**Statement.**

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Proof.**
By manipulating the definition of the non-central chi-square density (3.4) we can show the identity

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

**Note (addendum).** Mathematical completion (omitted proof of (15.12)): For any $r \gt 0$ and $x \gt 0$, item 2 of `Theorem A.28` ($\Gamma(\frac{r + 2}{2}) = \frac{r}{2}\Gamma(\frac{r}{2}){}$) implies $\frac{r}{x}f _ {r+2}(x) = \frac{r}{x}\frac{x^{r/2}e^{-x/2}}{2^{(r+2)/2}\frac{r}{2}\Gamma(r/2)} = f _ {r}(x)$. Expanding $f _ {K+2}(x, \lambda)$ and $f _ {K+4}(x, \lambda)$ via `Definition (3.19 non-central chi-square distribution)` (3.4) for $K \gt 0$, $x \gt 0$, and ${\lambda \ge 0}$ (with $0^{0} := 1$ at $\lambda = 0$; companion `hansen_2022_econometrics :: Theorem 28.16`) gives $\frac{K}{x}f _ {K+2}(x, \lambda) + \frac{\lambda}{x}f _ {K+4}(x, \lambda) = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}(\frac{\lambda}{2})^{i}\frac{K}{x}f _ {K+2i+2}(x) + \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}\frac{2(\lambda/2)^{i+1}}{x}f _ {K+2(i+1)+2}(x)$. Re-indexing the second sum by $j = i + 1 \ge 1$ and using $\frac{2}{(j - 1)!} = \frac{2j}{j!}$ (which vanishes at $j = 0$) combines the two absolutely convergent series into $\sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}\frac{K + 2j}{x}f _ {K+2j+2}(x) = \sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}f _ {K+2j}(x) = f _ {K}(x, \lambda)$, applying $\frac{r}{x}f _ {r+2}(x) = f _ {r}(x)$ with $r = K + 2j \gt 0$ (this recurrence also proves Bock (1975, Theorem B) in `hansen_2022_econometrics :: Theorem 28.17`).

**Note.** In the proof of Theorem 15.7 the source attributes the identity to manipulating the density in (3.4). It gives no intermediate algebra. Here f_K is the noncentral chi-square density. Section 15.9 Technical Proofs. Source passage: Ch_15/Ch_15.md, lines 406-408; proof lines 404-408; manuscript p. 314.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L499-L577)
