[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.2

**Depends on:** Definition (8.3 centered and scaled sample mean), Result (8.5 cumulant generating function of the scaled mean)

**Regime.** i.i.d. observations with a finite MGF, centered as in Section 8.5.

**Delivers.** Pointwise convergence of the scaled sample mean’s MGF to that of a centered normal with variance σ².

**Statement.**
**Theorem 8.2** For random variables with a finite MGF

$$
    M _ {n}(t)=𝔼\left[\exp \left(t Z _ {n}\right)\right] \rightarrow \exp \left(\frac{t^{2} \sigma^{2}}{2}\right) .
$$

**Referenced equations:**

$$
    K(s)=\kappa _ {0}+s \kappa _ {1}+s^{2} \frac{\kappa _ {2}}{2}+s^{3} \frac{\kappa _ {3}}{6}+\cdots . \qquad (8.2)
$$

$$
    K _ {n}(t)=\log M _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right) . \qquad (8.1)
$$

**Proof.**
Instead of the power series expansion (8.2) use the mean-value expansion

$$
    K(s)=K(0)+s K^{\prime}(0)+\frac{s^{2}}{2} K^{\prime \prime}\left(s^{\ast}\right)
$$

where $s^{\ast}$ lies between 0 and $s$. Since $𝔼\left[X^{2}\right]\lt\infty$ the second derivative $K^{\prime \prime}(s)$ is continuous at 0 so this expansion is valid for small $s$. Since $K(0)=K^{\prime}(0)=0$ this implies $K(s)=\frac{s^{2}}{2} K^{\prime \prime}\left(s^{\ast}\right)$. Inserted into (8.1) this implies

$$
    K _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right)=\frac{t^{2}}{2} K^{\prime \prime}\left(\frac{t^{\ast}}{\sqrt{n}}\right)
$$

where $t^{\ast}$ lies between 0 and $t / \sqrt{n}$. For any $t, t / \sqrt{n} \rightarrow 0$ as $n \rightarrow \infty$ and thus $K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right) \rightarrow K^{\prime \prime}(0)=\sigma^{2}$. It follows that

$$
    K _ {n}(t) \rightarrow \frac{t^{2} \sigma^{2}}{2}
$$

and hence $M _ {n}(t) \rightarrow \exp \left(t^{2} \sigma^{2} / 2\right)$ as stated.

**Note (printed slip).** The proof writes $K _ {n}(t)=\frac{t^{2}}{2} K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right)$ and then says that $t^{\ast}$ lies between 0 and $t / \sqrt{n}$. With the argument written as $t^{\ast} / \sqrt{n}$, it is $t^{\ast}$ that lies between 0 and $t$, and $t^{\ast} / \sqrt{n}$ that lies between 0 and $t / \sqrt{n}$. The limit $K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right) \rightarrow K^{\prime \prime}(0)$ is not affected.

**Note (addendum).** Mathematical completion: Assume $X _ 1, X _ 2, \dots$ are i.i.d. with mean $\mu = 𝔼[X]$, variance $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X]$, $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)$, and a finite MGF on an open neighborhood $(-t _ 0, t _ 0)$ of ${0}$ ($t _ 0 \gt 0$), i.e., $M(s) = 𝔼[\exp(s(X - \mu))] \lt \infty$ for $\vert s\vert \lt t _ 0$ (for any fixed $t \in ℝ$, $\vert t/\sqrt{n}\vert \lt t _ 0$ holds for all $n \gt (t/t _ 0)^2$, so $M _ n(t) \lt \infty$ eventually and converges to $\exp(t^2\sigma^2/2)$ for every $t \in ℝ$, even when $M(s) = +\infty$ for some $\vert s\vert \ge t _ 0$, as in $\mathop{\mathrm{exponential}}\nolimits(1)$ where $t _ 0 = 1$ and $M(s) = +\infty$ exactly for $s \ge 1$). In the printed proof, note that $𝔼[X^2] \lt \infty$ alone does not make $M(s)$ or $K(s) = \log M(s)$ finite away from ${0}$ or justify Lagrange's expansion; rather, finiteness of $M(s)$ on $(-t _ 0, t _ 0)$ yields $C^2$ smoothness via the Dominated Convergence Theorem (`Theorem A.26`): choose $0 \lt r \lt r _ 1 \lt t _ 0$ so that $\pm r _ 1 \in (-t _ 0, t _ 0)$ and hence $e^{r _ 1 Y} + e^{-r _ 1 Y} \in L^1$ for $Y = X - \mu$. For all $\vert s\vert \le r$ and $k \in \lbrace0, 1, 2\rbrace$, using $\frac{((r _ 1 - r)\vert y\vert)^k}{k!} \le e^{(r _ 1 - r)\vert y\vert}$ gives $\vert Y\vert^k e^{sY} \le \vert Y\vert^k e^{r\vert Y\vert} \le k!(r _ 1 - r)^{-k}e^{r _ 1\vert Y\vert} \le k!(r _ 1 - r)^{-k}(e^{r _ 1 Y} + e^{-r _ 1 Y}) \in L^1$. Applying differentiation under the expectation (`Theorem A.22` and `Theorem A.26`) twice on $(-r, r)$ gives $M \in C^2((-r, r))$ with $M(0) = 1$, $M^{\prime}(0) = 𝔼[Y] = 0$, and $M^{\prime\prime}(0) = 𝔼[Y^2] = \sigma^2$; since $M(s) \gt 0$, `Theorem A.9` and `Theorem A.10` give $K = \log M \in C^2((-r, r))$ with $K(0) = K^{\prime}(0) = 0$ and $K^{\prime\prime}(s) = (M^{\prime\prime}(s)M(s) - M^{\prime}(s)^2)/M(s)^2 \to \sigma^2$ as $s \to 0$. Applying Lagrange's Taylor formula (`Theorem A.16`) on $(-r, r)$ for $n \gt (t/r)^2$ produces $t _ n^{\ast}$ between ${0}$ and $t$ with $K _ n(t) = \frac{t^2}{2}K^{\prime\prime}(t _ n^{\ast}/\sqrt{n}) \to \frac{t^2\sigma^2}{2}$ and $M _ n(t) = \exp(K _ n(t)) \to \exp(t^2\sigma^2/2)$.

**Note.** Section 8.5 also gives a power-series heuristic. The proof given here is the mean-value argument of Section 8.15. K is the log MGF of a centered observation and Kₙ is that of its scaled sample mean. The coefficients in (8.2) are the cumulants of X. Section 8.5 Convergence of the Moment Generating Function. Source passage: Ch_08/Ch_08.md, lines 125-129; proof lines 430-448; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L976-L1163)
