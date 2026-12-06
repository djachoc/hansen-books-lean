[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.2

**Depends on:** Assumption 7.2, Definition (7.3 covariance of the regression score), Theorem 6.3, Theorem 2.9

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Finiteness of the score covariance and multivariate normal convergence of the normalized score sum.

**Statement.**
**Theorem 7.2** Assumption 7.2 implies that

$$
    \Omega\lt\infty \qquad (7.6)
$$

and

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (7.7)
$$

as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
We show below that $\Omega$ has finite elements under a strengthening of Assumption 7.1. Since $X _ {i} e _ {i}$ is i.i.d., mean zero, and finite variance, the central limit theorem (Theorem 6.3) implies

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) .
$$

Assumption 7.2 implies that $\Omega\lt\infty$. To see this, take its $j \ell^{t h}$ element, $𝔼\left[X _ {j} X _ {\ell} e^{2}\right]$. Theorem 2.9.6 shows that $𝔼\left[e^{4}\right]\lt\infty$. By the expectation inequality (B.30), the $j \ell^{th}$ element of $\Omega$ is bounded by

$$
    \left\vert 𝔼\left[X _ {j} X _ {\ell} e^{2}\right]\right\vert \leq 𝔼\left\vert X _ {j} X _ {\ell} e^{2}\right\vert=𝔼\left[\left\vert X _ {j}\right\vert\left\vert X _ {\ell}\right\vert e^{2}\right] .
$$

By two applications of the Cauchy-Schwarz inequality (B.32), this is smaller than

$$
    \left(𝔼\left[X _ {j}^{2} \mkern0mu X _ {\ell}^{2}\right]\right)^{1 / 2}\left(𝔼\left[e^{4}\right]\right)^{1 / 2} \leq\left(𝔼\left[X _ {j}^{4}\right]\right)^{1 / 4}\left(𝔼\left[X _ {\ell}^{4}\right]\right)^{1 / 4}\left(𝔼\left[e^{4}\right]\right)^{1 / 2}\lt\infty
$$

where the finiteness holds under Assumption 7.2.2 and 7.2.3. Thus $\Omega\lt\infty$.

An alternative way to show that the elements of $\Omega$ are finite is by using a matrix norm $\Vert\cdot\Vert$ (See Appendix A.23). Then by the expectation inequality, the Cauchy-Schwarz inequality, Assumption 7.2.3, and $𝔼\left[e^{4}\right]\lt\infty$,

$$
    \Vert\Omega\Vert \leq 𝔼\left\Vert X X^{\prime} e^{2}\right\Vert=𝔼\left[\Vert X\Vert^{2} e^{2}\right] \leq\left(𝔼\Vert X\Vert^{4}\right)^{1 / 2}\left(𝔼\left[e^{4}\right]\right)^{1 / 2}\lt\infty .
$$

This is a more compact argument (often described as more *elegant*) but such manipulations should not be done without understanding the notation and the applicability of each step of the argument.

Regardless, the finiteness of the covariance matrix means that we can apply the multivariate CLT (Theorem 6.3).

**Note (addendum).** Mathematical completion: In (7.6), the shorthand $\Omega \lt \infty$ denotes entrywise finiteness $\vert\Omega _ {j\ell}\vert \lt \infty$ for all $1 \le j, \ell \le k$ (equivalently $\mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), not a Loewner matrix inequality. In the matrix-norm derivation, the exact identity $\Vert XX'e^{2}\Vert = \Vert X\Vert^{2}e^{2}$ holds for both the Frobenius norm $\Vert 𝑨\Vert _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨'𝑨))^{1/2}$ ($\Vert xx'\Vert _ {F} = ((x'x)^{2})^{1/2} = \Vert x\Vert^{2}$) and the spectral norm $\Vert 𝑨\Vert _ {\mathrm{op}} = \lambda _ {\max}(𝑨'𝑨)^{1/2}$ (Horn and Johnson (2012, Example 5.6.6)). Under `Assumption 7.2` (or the weaker condition $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), $U _ {i} := X _ {i}e _ {i}$ ($i \ge 1$) are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors with $𝔼[U _ {1}] = 0$ and $𝔼\Vert U _ {1}\Vert^{2} = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, so the Multivariate Lindeberg–Lévy CLT (`Theorem 6.3`; `hansen_2022_probabilitystatistics :: Theorem 8.4` and `hansen_2022_probabilitystatistics :: Theorem 8.5` via Cramér–Wold and characteristic functions) yields $n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i} \xrightarrow{d} \mathrm{N}(0, \Omega)$, permitting singular ${\Omega \ge 0}$ (`Result (6.4 singular covariance in the CLT)`). If $𝔼[\Vert X\Vert^{2}e^{2}] = \infty$ (e.g., $X \sim t _ {3}$ and $e = \xi X$ with independent ${\xi \in \lbrace\pm 1\rbrace}$), $n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i}$ fails to converge to a normal law.

**Note.** Section 7.3 gives the CLT step and establishes finiteness both elementwise and by a matrix norm. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 167-179; proof lines 128-132, 143-165; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L726-L774). Also: [`theorem_7_2`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L686-L724)
