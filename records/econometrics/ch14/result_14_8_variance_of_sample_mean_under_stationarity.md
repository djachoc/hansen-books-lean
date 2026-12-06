[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.8 variance of sample mean under stationarity)

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.7 ergodicity), Theorem 14.7, hansen_2022_probabilitystatistics :: Theorem A.5, Result (Markov's Inequality (standard form) B.36)

**Regime.** strictly stationary and ergodic scalar Y_t with finite variance var[Y] = sigma^2 < infty

**Delivers.** exact variance identity (14.8) for Y_bar and convergence var[Y_bar] -> 0 and Y_bar ->\_p mu via (14.9)

**Statement.**

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\bar{Y}] & =\frac{1}{n^{2}}\left(n \sigma^{2}+2(n-1) \gamma(1)+2(n-2) \gamma(2)+\cdots+2 \gamma(n-1)\right) \cr
    & =\frac{\sigma^{2}}{n}+\frac{2}{n} \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell) . \qquad (14.8)
    \end{aligned}
$$

$$
    \frac{2}{n} \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell)=\frac{2}{n^{2}} \sum _ {\ell=1}^{n-1} \sum _ {j=1}^{\ell} \gamma(j)=\sum _ {\ell=1}^{n-1} w _ {n \ell}\left(\frac{1}{\ell} \sum _ {j=1}^{\ell} \gamma(j)\right) \longrightarrow 0 . \qquad (14.9)
$$

**Proof.**
By direct calculation

$$
    \mathop{\mathrm{var}}\nolimits[\bar{Y}]=\frac{1}{n^{2}} \sum _ {t=1}^{n} \sum _ {j=1}^{n} \gamma(t-j)
$$

where $\gamma(\ell)=\mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right)$. The double sum is over all elements of an $n \times n$ matrix whose $t j^{t h}$ element is $\gamma(t-j)$. The diagonal elements are $\gamma(0)=\sigma^{2}$, the first off-diagonal elements are $\gamma(1)$, the second off-diagonal elements are $\gamma(2)$ and so on. This means that there are precisely $n$ diagonal elements equalling $\sigma^{2}, 2(n-1)$ equalling $\gamma(1)$, etc. Thus the above equals

This is a rather intruiging expression. It shows that the variance of the sample mean precisely equals $\sigma^{2} / n$ (which is the variance of the sample mean under i.i.d. sampling) plus a weighted Cesàro mean of the autocovariances. The latter is zero under i.i.d. sampling but is non-zero otherwise. Theorem 14.7 shows that the Cesàro mean of the autocovariances converges to zero. Let $w _ {n \ell}=2\left(\ell / n^{2}\right)$, which satisfy the conditions of the Toeplitz Lemma (Theorem A. 5 of Probability and Statistics for Economists). Then

Together, we have shown that (14.8) is $o(1)$ under ergodicity. Hence $\mathop{\mathrm{var}}\nolimits[\bar{Y}] \rightarrow 0$. Markov's inequality establishes that $\bar{Y} \underset{p}{\longrightarrow} \mu$.

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is scalar covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$). First, verify the exact summation-by-parts identity in (14.9): set $A _ k := \sum _ {j=1}^k \gamma(j)$ for $k \ge 1$ and $A _ 0 := 0$, so $\gamma(k) = A _ k - A _ {k-1}$; then $\sum _ {k=1}^{n-1}(n - k)\gamma(k) = \sum _ {k=1}^{n-1}(n - k)A _ k - \sum _ {k=1}^{n-1}(n - k)A _ {k-1} = \sum _ {k=1}^{n-1}(n - k)A _ k - \sum _ {m=1}^{n-2}(n - 1 - m)A _ m = A _ {n-1} + \sum _ {k=1}^{n-2} A _ k = \sum _ {\ell=1}^{n-1} A _ \ell$, multiplying by $2/n^2$ yields (14.9) $\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] = \frac{\gamma(0)}{n} + \sum _ {\ell=1}^{n-1}\frac{2\ell}{n^2}\big(\frac{1}{\ell}\sum _ {k=1}^\ell \gamma(k)\big)$. Second, to apply Toeplitz's Lemma (`hansen_2022_probabilitystatistics :: Theorem A.5`), note that $w _ {n\ell} := \frac{2\ell}{n^2}$ ($\ell = 1, \dots, n - 1$) satisfies $w _ {n\ell} \ge 0$, $\lim _ {n \to \infty} w _ {n\ell} = 0$ for each fixed $\ell$, and $\sum _ {\ell=1}^{n-1} w _ {n\ell} = \frac{2}{n^2}\frac{(n-1)n}{2} = 1 - \frac{1}{n} \to 1$ (rescaling $w _ {n\ell}$ by $\frac{n}{n-1} \to 1$ matches the unit-sum normalization $\sum w _ {n\ell} = 1$ in `hansen_2022_probabilitystatistics :: Theorem A.5`), so whenever the Cesàro means $a _ \ell := \frac{1}{\ell}\sum _ {k=1}^\ell \gamma(k) \to 0$ as $\ell \to \infty$ (which holds a fortiori under (14.5) since $\vert a _ \ell\vert \le \frac{1}{\ell}\sum _ {k=1}^\ell \vert\gamma(k)\vert \to 0$), we obtain $\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] \to 0$ and, by Chebyshev's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.1`), $\bar{Y} _ n \xrightarrow{p} \mu$. Third, under the stronger absolute summability condition $\sum _ {k=-\infty}^\infty \vert\gamma(k)\vert \lt \infty$ (`Theorem 14.15`, Brockwell and Davis (1991, Theorem 7.1.1)), scaling by $n$ gives $n\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] = \gamma(0) + 2\sum _ {k=1}^{n-1}\big(1 - \frac{k}{n}\big)\gamma(k) = \sum _ {k=-\infty}^\infty \big(1 - \frac{\vert k\vert}{n}\big)\mathbb{1} _ {\lbrace\vert k\vert \lt n\rbrace}\gamma(k)$; since $\vert(1 - \vert k\vert/n)\mathbb{1} _ {\lbrace\vert k\vert \lt n\rbrace}\gamma(k)\vert \le \vert\gamma(k)\vert$ with $\sum _ {k \in ℤ} \vert\gamma(k)\vert \lt \infty$ and $(1 - \vert k\vert/n)\mathbb{1} _ {\lbrace\vert k\vert \lt n\rbrace} \to 1$ pointwise for every $k \in ℤ$, the Dominated Convergence Theorem on $(ℤ, \text{counting measure})$ yields the exact long-run variance limit $\lim _ {n \to \infty} n\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] = \gamma(0) + 2\sum _ {k=1}^\infty \gamma(k) = \sum _ {k=-\infty}^\infty \gamma(k)$.

**Note.** Derived directly in Section 14.8 as a proof of the Ergodic Theorem in the scalar finite-variance case. Section 14.8 Ergodic Theorem. Source passage: Ch_14/Ch_14.md, lines 265-270, 274-276; proof lines 257-263, 272-272, 278-278; manuscript p. 453.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StationarySums.lean#L120-L178)
