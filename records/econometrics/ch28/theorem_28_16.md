[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.16

**Depends on:** Definition (28.32 non-central chi-square density expansion)

**Regime.** Deterministic analytical identity for the non-central chi-square density $f _ K(x,\lambda)$ in (28.37) for $x\gt0$, $K\geq 1$, and ${\lambda\geq 0}$.

**Delivers.** Recursive identity $f _ K(x,\lambda)=\frac{K}{x}f _ {K+2}(x,\lambda)+\frac{\lambda}{x}f _ {K+4}(x,\lambda)$.

**Statement.**
**Theorem 28.16** The non-central chi-square density function (28.37) obeys the recursive relationship $f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda)$.

**Referenced equations:**

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

**Proof.** Not proved in source. The book says: "The proof of Theorem 28.16 is a straightforward manipulation of the non-central chi-square density function (28.37)."

**Note (addendum).** Mathematical completion (omitted proof of the non-central chi-square density recurrence): Assume $x \gt 0$, $K \gt 0$, and ${\lambda \ge 0}$ (with $0^{0} := 1$ at $\lambda = 0$; cf. `hansen_2022_probabilitystatistics :: Result (15.9 noncentral chi-square density recurrence)`). First, for any $r \gt 0$ and $x \gt 0$, the Gamma functional equation $\Gamma(\frac{r + 2}{2}) = \frac{r}{2}\Gamma(\frac{r}{2})$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) yields $\frac{r}{x}f _ {r+2}(x) = \frac{r}{x}\frac{x^{r/2}e^{-x/2}}{2^{(r+2)/2}\frac{r}{2}\Gamma(r/2)} = \frac{x^{r/2 - 1}e^{-x/2}}{2^{r/2}\Gamma(r/2)} = f _ {r}(x)$. Expanding $f _ {K+2}(x, \lambda)$ and $f _ {K+4}(x, \lambda)$ via (28.37) gives $\frac{K}{x}f _ {K+2}(x, \lambda) + \frac{\lambda}{x}f _ {K+4}(x, \lambda) = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}(\frac{\lambda}{2})^{i}\frac{K}{x}f _ {K+2i+2}(x) + \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}\frac{2(\lambda/2)^{i+1}}{x}f _ {K+2(i+1)+2}(x)$. Re-indexing the second sum by $j = i + 1 \ge 1$ and using $\frac{2}{(j - 1)!} = \frac{2j}{j!}$ (which equals ${0}$ at $j = 0$) merges the two absolutely convergent series into $\sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}\frac{K + 2j}{x}f _ {K+2j+2}(x) = \sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}f _ {K+2j}(x) = f _ {K}(x, \lambda)$, applying $\frac{r}{x}f _ {r+2}(x) = f _ {r}(x)$ at $r = K + 2j \gt 0$.

**Note.** Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1840-1840; manuscript p. 918.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L213-L220)
