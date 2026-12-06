[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.3

**Depends on:** Theorem 8.1, Theorem 8.2

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Convergence in distribution of the centered and scaled sample mean to N(0, σ²).

**Statement.**
**Theorem 8.3 Lindeberg-Lévy Central Limit Theorem (CLT)** If $X _ {i}$ are i.i.d. and $𝔼\left[X^{2}\right]\lt\infty$ then as $n \rightarrow$ $\infty$

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)
$$

where $\mu=𝔼[X]$ and $\sigma^{2}=𝔼\left[(X-\mu)^{2}\right]$.

**Proof.**
Theorem 8.2 showed that the MGF of $Z _ {n}$ converges to $\exp \left(t^{2} \sigma^{2} / 2\right)$. This is the MGF of the $\mathrm{N}\left(0, \sigma^{2}\right)$ distribution. Combined with the Lévy continuity theorem this proves that $Z _ {n}$ converges in distribution to $\mathrm{N}\left(0, \sigma^{2}\right)$. This theorem applies to any random variable which has a finite MGF, which includes many examples but excludes others such as the Pareto and student t. To avoid this restriction the proof can be updated using the characteristic function $C _ {n}(t)=𝔼\left[\exp \left(i t Z _ {n}\right)\right]$ which exists for all random variables and yields the same asymptotic approximation. It turns out that a sufficient condition is a finite variance. No other condition is needed.

**Note (addendum).** Mathematical completion (complete characteristic-function proof under $𝔼[X^2] \lt \infty$ removing the MGF restriction): Assume $(X _ i) _ {i \ge 1}$ are mutually independent and identically distributed with $𝔼[X^2] \lt \infty$ (sharp at $\sqrt{n}$ scaling: for $X _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$, $\sqrt{n}\bar{X} _ n \stackrel{d}{=} \sqrt{n}X _ 1$ diverges in probability; cf. `hansen_2022_econometrics :: Theorem 6.3`). Let $Y _ i = X _ i - \mu$, so $(Y _ i) _ {i \ge 1}$ are i.i.d. with $𝔼\vert X _ 1\vert \le (𝔼[X _ 1^2])^{1/2} \lt \infty$, $𝔼[Y _ 1] = 0$, and $𝔼[Y _ 1^2] = \sigma^2 \in [0, \infty)$. Following van der Vaart (1998, Proposition 2.17), Bass (2024, Theorem 21.46), and Davidson (1994, Theorem 23.3), for every $u \in ℝ$ integration by parts (`Theorem A.21`) gives $e^{iu} - 1 - iu + \frac{1}{2}u^2 = -\int _ 0^u (u - s)(e^{is} - 1)\thinspace ds$; using $\vert e^{is} - 1\vert = \vert2\sin(s/2)\vert \le \min(\vert s\vert, 2)$ yields the global remainder bound $\vert e^{iu} - 1 - iu + \frac{1}{2}u^2\vert \le \min(\vert u\vert^3/6, u^2)$. Let $\varphi(s) := 𝔼[e^{isY _ 1}]$ ($s \in ℝ$), which exists for every distribution (Bass (2024, Proposition 21.37)). Since $𝔼[Y _ 1] = 0$ and $𝔼[Y _ 1^2] = \sigma^2$, $\vert\varphi(s) - (1 - \frac{1}{2}\sigma^2 s^2)\vert = \vert 𝔼[e^{isY _ 1} - 1 - isY _ 1 + \frac{1}{2}s^2 Y _ 1^2]\vert \le s^2 𝔼[Y _ 1^2 \min(\vert s\vert\thinspace\vert Y _ 1\vert/6, 1)]$. Because $Y _ 1^2 \min(\vert s\vert\thinspace\vert Y _ 1\vert/6, 1) \to 0$ pointwise as $s \to 0$ and is dominated by $Y _ 1^2 \in L^1$, `Theorem A.26` gives $\varphi(s) = 1 - \frac{1}{2}\sigma^2 s^2 + o(s^2)$ as $s \to 0$ (equivalently $\varphi \in C^2(ℝ)$ with $\varphi(0) = 1, \varphi^{\prime}(0) = 0, \varphi^{\prime\prime}(0) = -\sigma^2$ by Bass (2024, Proposition 21.43) and `Theorem A.15`). Fix $t \in ℝ$. By mutual independence (Bass (2024, Proposition 21.38)), $Z _ n = n^{-1/2}\sum _ {i=1}^n Y _ i$ has characteristic function $\varphi _ {Z _ n}(t) = a _ n^n$ where $a _ n := \varphi(t/\sqrt{n}) = 1 - \frac{\sigma^2 t^2}{2n} + o(n^{-1})$ satisfies $\vert a _ n\vert \le 1$. Set $b _ n := \exp(-\sigma^2 t^2 / (2n)) \in (0, 1]$, so $\vert b _ n\vert \le 1$, $b _ n^n = \exp(-\sigma^2 t^2 / 2)$, and $b _ n = 1 - \frac{\sigma^2 t^2}{2n} + O(n^{-2})$. Avoiding multi-valued complex logarithms via the telescoping bound $\vert a _ n^n - b _ n^n\vert = \vert(a _ n - b _ n)\sum _ {j=0}^{n-1} a _ n^j b _ n^{n-1-j}\vert \le n\vert a _ n - b _ n\vert$ yields $\vert\varphi _ {Z _ n}(t) - \exp(-\sigma^2 t^2 / 2)\vert \le n \cdot o(n^{-1}) \to 0$. Since $\exp(-\sigma^2 t^2 / 2)$ is the characteristic function of $\mathrm{N}(0, \sigma^2)$ (`Definition 5.2` and van der Vaart (1998, Example 2.14), equal to $\delta _ 0$ when $\sigma^2 = 0$), Lévy's Continuity Theorem in van der Vaart (1998, Theorem 2.13) yields $Z _ n \xrightarrow{d} \mathrm{N}(0, \sigma^2)$ (whereas dividing by $\sigma$ to write $\sqrt{n}(\bar{X} _ n - \mu)/\sigma \xrightarrow{d} \mathrm{N}(0, 1)$ additionally requires ${\sigma \gt 0}$; for non-identically distributed arrays see `Theorem 9.1` and `hansen_2022_econometrics :: Theorem 6.4`).

**Note.** The paragraph before the statement proves the finite-MGF case and identifies the characteristic-function extension for finite variance. The chapter does not work through that extension. Section 8.6 Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 137-143; proof lines 135-135; manuscript p. 169.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L33-L48)
