[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 2 of 9

### Theorem 14.9

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.5, Theorem 14.7, Result (14.8 variance of sample mean under stationarity), Result (Markov's Inequality (standard form) B.36), Result (Triangle Inequality B.1), Result (Jensen's Inequality B.27)

**Regime.** strictly stationary and ergodic Y_t in R^m with E&#124;&#124;Y&#124;&#124; < infty

**Delivers.** L^1 convergence E&#124;&#124;Y_bar - mu&#124;&#124; -> 0 and convergence in probability Y_bar ->\_p mu

**Statement.**
**Theorem 14.9 Ergodic Theorem.**
If $Y _ {t} \in ℝ^{m}$ is strictly stationary, ergodic, and $𝔼\Vert Y\Vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    𝔼\Vert\bar{Y}-\mu\Vert \longrightarrow 0 \qquad (14.6)
$$

and

$$
    \bar{Y} \underset{p}{\longrightarrow} \mu \qquad (14.7)
$$

where $\mu=𝔼[Y]$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right)=0 . \qquad (14.4)
$$

$$
    \frac{2}{n} \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell)=\frac{2}{n^{2}} \sum _ {\ell=1}^{n-1} \sum _ {j=1}^{\ell} \gamma(j)=\sum _ {\ell=1}^{n-1} w _ {n \ell}\left(\frac{1}{\ell} \sum _ {j=1}^{\ell} \gamma(j)\right) \longrightarrow 0 . \qquad (14.9)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

**Proof.**
We show (14.6). (14.7) follows by Markov's inequality (B.36).

Without loss of generality we focus on the scalar case and assume $𝔼\left[Y _ {t}\right]=0$. Fix ${\epsilon\gt0}$. Pick $B$ large enough such that

$$
    𝔼\left\vert Y _ {t} \mathbb{1}\left\lbrace\left\vert Y _ {t}\right\vert\gt B\right\rbrace\right\vert \leq \frac{\epsilon}{4} \qquad (14.63)
$$

which is feasible because $𝔼\left\vert Y _ {t}\right\vert\lt\infty$. Define

$$
    \begin{aligned}
    W _ {t} & =Y _ {t} \mathbb{1}\left\lbrace\left\vert Y _ {t}\right\vert \leq B\right\rbrace-𝔼\left[Y _ {t} \mathbb{1}\left\lbrace\left\vert Y _ {t}\right\vert \leq B\right\rbrace\right] \cr
    Z _ {t} & =Y _ {t} \mathbb{1}\left\lbrace\left\vert Y _ {t}\right\vert\gt B\right\rbrace-𝔼\left[Y _ {t} \mathbb{1}\left\lbrace\left\vert Y _ {t}\right\vert\gt B\right\rbrace\right] .
    \end{aligned}
$$

Notice that $W _ {t}$ is a bounded transformation of the ergodic series $Y _ {t}$. Thus by (14.4) and (14.9) there is an $n$ sufficiently large so that

$$
    \frac{\mathop{\mathrm{var}}\nolimits\left[W _ {t}\right]}{n}+\frac{2}{n} \sum _ {m=1}^{n}\left(1-\frac{m}{n}\right) \mathop{\mathrm{cov}}\nolimits\left(W _ {t}, W _ {j}\right) \leq \frac{\epsilon^{2}}{4} \qquad (14.64)
$$

By the triangle inequality (B.1)

$$
    𝔼\vert\bar{Y}\vert=𝔼\vert\bar{W}+\bar{Z}\vert \leq 𝔼\vert\bar{W}\vert+𝔼\vert\bar{Z}\vert . \qquad (14.65)
$$

By another application of the triangle inequality and (14.63)

$$
    𝔼\vert\bar{Z}\vert \leq 𝔼\left\vert Z _ {t}\right\vert \leq 2 𝔼\left\vert Y _ {t} \mathbb{1}\left(\left\vert Y _ {t}\right\vert\gt B\right)\right\vert \leq \frac{\epsilon}{2} . \qquad (14.66)
$$

By Jensen's inequality (B.27), direct calculation, and (14.64)

$$
    \begin{aligned}
    (𝔼\vert\bar{W}\vert)^{2} & \leq 𝔼\left[\vert\bar{W}\vert^{2}\right] \cr
    & =\frac{1}{n^{2}} \sum _ {t=1}^{n} \sum _ {j=1}^{n} 𝔼\left[W _ {t} W _ {j}\right] \cr
    & =\frac{\mathop{\mathrm{var}}\nolimits\left[W _ {t}\right]}{n}+\frac{2}{n} \sum _ {m=1}^{n}\left(1-\frac{m}{n}\right) \mathop{\mathrm{cov}}\nolimits\left(W _ {t}, W _ {j}\right) \cr
    & \leq \frac{\epsilon^{2}}{4} .
    \end{aligned}
$$

Thus

$$
    𝔼\vert\bar{W}\vert \leq \frac{\epsilon}{2} . \qquad (14.67)
$$

Together, (14.65), (14.66) and (14.67) show that $𝔼\vert\bar{Y}\vert \leq \epsilon$. Since $\varepsilon$ is arbitrary, this establishes (14.6) as claimed.

**Note (printed slip).** In the proof, equation (14.64) and the variance expansion below it print $\mathop{\mathrm{cov}}\nolimits(W _ {t}, W _ {j})$ inside $\sum _ {m=1}^{n} (1 - m/n) \mathop{\mathrm{cov}}\nolimits(W _ {t}, W _ {j})$; read $\mathop{\mathrm{cov}}\nolimits(W _ {t}, W _ {t+m})$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.9): Three points complete the printed truncation proof for Lean 4 formalization. First, `Theorem 14.9` is stated for vectors $Y _ t \in ℝ^m$ with $𝔼\Vert Y _ t\Vert \lt \infty$, whereas the printed proof treats a scalar $Y _ t$: for $m \ge 1$, each coordinate $Y _ {j t}$ ($1 \le j \le m$) is a measurable function $\pi _ j(Y _ t)$ of $(Y _ t)$ satisfying strict stationarity and ergodicity by `Theorem 14.5` with $𝔼\vert Y _ {jt}\vert \le 𝔼\Vert Y _ t\Vert \lt \infty$, so applying the scalar proof coordinatewise gives $𝔼\vert\bar{Y} _ {jn} - \mu _ j\vert \to 0$ for each $j$, whence $𝔼\Vert\bar{Y} _ n - \mu\Vert \le \sum _ {j=1}^m 𝔼\vert\bar{Y} _ {jn} - \mu _ j\vert \to 0$, and Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) yields $\bar{Y} _ n \xrightarrow{p} \mu$. Second, in the scalar variance expansion on p. 500, $V _ {1t} = Y _ t\mathbb{1}\lbrace\vert Y _ t\vert \le M\rbrace - \mu _ 1$ is bounded ($\vert V _ {1t}\vert \le 2M$, so $𝔼[V _ {1t}^2] \le 4M^2 \lt \infty$), and by covariance stationarity of $V _ {1t}$, $\mathop{\mathrm{var}}\nolimits[\bar{V} _ {1n}] = \frac{1}{n}\mathop{\mathrm{var}}\nolimits[V _ {10}] + \frac{2}{n}\sum _ {k=1}^{n-1}\big(1 - \frac{k}{n}\big)\mathop{\mathrm{cov}}\nolimits(V _ {1t}, V _ {1,t-k})$ (an exact identity, slightly sharper than the printed $\le \frac{1}{n}\mathop{\mathrm{var}}\nolimits[V _ {1t}] + \frac{2}{n}\sum _ {k=1}^{n-1}\mathop{\mathrm{cov}}\nolimits(V _ {1t}, V _ {1,t-k})$ since $\mathop{\mathrm{cov}}\nolimits(V _ {1t}, V _ {1,t-k})$ can be negative!). To remove the ${1} - k/n$ weight cleanly without assuming $\mathop{\mathrm{cov}}\nolimits(V _ {1t}, V _ {1,t-k}) \ge 0$, apply summation by parts as in (14.9): setting $C _ j := \sum _ {k=1}^j \mathop{\mathrm{cov}}\nolimits(V _ {10}, V _ {1,-k})$ (with $C _ 0 := 0$), `Theorem 14.7` with $\ell = 0$ and $g(y) = h(y) = y\mathbb{1}\lbrace\vert y\vert \le M\rbrace - \mu _ 1$ gives $j^{-1}C _ j \to 0$ as $j \to \infty$, and $\frac{2}{n}\sum _ {k=1}^{n-1}(1 - \frac{k}{n})(C _ k - C _ {k-1}) = \frac{2}{n^2}\sum _ {k=1}^{n-1} C _ k = \sum _ {k=1}^{n-1} \frac{2k}{n^2}\big(\frac{C _ k}{k}\big) \to 0$ by Toeplitz's Lemma (`hansen_2022_probabilitystatistics :: Theorem A.5`, since $\sum _ {k=1}^{n-1} \frac{2k}{n^2} = \frac{n-1}{n} \to 1$), fixing the signed-covariance step rigorously! Third, by Birkhoff's Pointwise Ergodic Theorem (Davidson (1994, Theorem 13.12)), under the identical hypotheses $\bar{Y} _ n \to \mu$ holds $ℙ$-a.s. as well as in $L^1$ and probability; both ergodicity (`Example 14.2`, $Y _ t = Z \sim \mathrm{N}(0, 1)$ has $\bar{Y} _ n = Z \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$) and integrability ($Y _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$ has $\bar{Y} _ n \sim \mathrm{Cauchy}(0, 1)$ for all $n$) are indispensable.

**Note.** Section 14.47 proves the general finite-first-moment case by truncation; Section 14.8 also gives a direct variance proof for the scalar finite-variance case. Section 14.8 Ergodic Theorem. Source passage: Ch_14/Ch_14.md, lines 238-251; proof lines 2247-2299; manuscript p. 453.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ErgodicAverages.lean#L277-L348)

---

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

---

### Definition (14.9 information set and conditional expectation)

**Depends on:** none

**Statement.**
Now we wish to define a conditional expectation given an infinite past history. Specifically, we wish to define

$$
    𝔼 _ {t-1}\left[Y _ {t}\right]=𝔼\left[Y _ {t} \mid Y _ {t-1}, Y _ {t-2}, \ldots\right] . \qquad (14.10)
$$

the expected value of $Y _ {t}$ given the history $\widetilde{Y} _ {t-1}=\left(Y _ {t-1}, Y _ {t-2}, \ldots\right)$ up to time $t$. Intuitively, $𝔼 _ {t-1}\left[Y _ {t}\right]$ is the mean of the conditional distribution, the latter reflecting the information in the history. Mathematically this cannot be defined using (2.6) as the latter requires a joint density for $\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right)$ which does not make much sense. Instead, we can appeal to Theorem 2.13 which states that the conditional expectation (14.10) exists if $𝔼\left\vert Y _ {t}\right\vert\lt\infty$ and the probabilities $ℙ\left[\widetilde{Y} _ {t-1} \in A\right]$ are defined. The latter events are discussed in the previous paragraph. Thus the conditional expectation is well defined.

In this textbook we have avoided measure-theoretic terminology to keep the presentation accessible, and because it is my belief that measure theory is more distracting than helpful. However, it is standard in the time series literature to follow the measure-theoretic convention of writing (14.10) as the conditional expectation given a $\sigma$-field. So at the risk of being overly-technical we will follow this convention and write the expectation (14.10) as $𝔼\left[Y _ {t} \mid ℱ _ {t-1}\right]$ where $ℱ _ {t-1}=\sigma\left(\widetilde{Y} _ {t-1}\right)$ is the $\sigma$-field generated by the history $\widetilde{Y} _ {t-1}$. A $\sigma$**-field** (also known as a $\sigma$-algebra) is a collection of sets satisfying certain regularity conditions ${ }^{2}$. See *Probability and Statistics for Economists*, Section 1.14. The $\sigma$-field generated by a random variable $Y$ is the collection of measurable events involving $Y$. Similarly, the $\sigma$-field generated by an infinite history is the collection of measurable events involving this history. Intuitively, $ℱ _ {t-1}$ contains all the information available in the history $\widetilde{Y} _ {t-1}$. Consequently, economists typically call $ℱ _ {t-1}$ an **information set** rather than a $\sigma$-field. As I said, in this textbook we endeavor to avoid measure theoretic complications so will follow the economists' label rather than the probabilists', but use the latter's notation as is conventional. To summarize, we will write $ℱ _ {t}=\sigma\left(Y _ {t}, Y _ {t-1}, \ldots\right)$ to indicate the information set generated by an infinite history $\left(Y _ {t}, Y _ {t-1}, \ldots\right)$, and will write (14.10) as $𝔼\left[Y _ {t} \mid ℱ _ {t-1}\right]$.

First, they are nested: $ℱ _ {t-1} \subset ℱ _ {t}$. This means that information accumulates over time. Information is not lost.

Second, it is important to be precise about which variables are contained in the information set. Some economists are sloppy and refer to "the information set at time $t$ " without specifying which variables are in the information set. It is better to be specific. For example, the information sets $ℱ _ {1 t}=$ $\sigma\left(Y _ {t}, Y _ {t-1}, \ldots\right)$ and $ℱ _ {2 t}=\sigma\left(Y _ {t}, X _ {t}, Y _ {t-1}, X _ {t-1} \ldots\right)$ are distinct even though they are both dated at time $t$.

Third, the conditional expectations (14.10) follow the law of iterated expectations and the conditioning theorem, thus

$$
    \begin{aligned}
    𝔼\left[𝔼\left[Y _ {t} \mid ℱ _ {t-1}\right] \mid ℱ _ {t-2}\right] & =𝔼\left[Y _ {t} \mid ℱ _ {t-2}\right] \cr
    𝔼\left[𝔼\left[Y _ {t} \mid ℱ _ {t-1}\right]\right] & =𝔼\left[Y _ {t}\right],
    \end{aligned}
$$

and

$$
    𝔼\left[Y _ {t-1} Y _ {t} \mid ℱ _ {t-1}\right]=Y _ {t-1} 𝔼\left[Y _ {t} \mid ℱ _ {t-1}\right] .
$$

**Referenced equations:**

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, the information sequence $(ℱ _ t) _ {t \in ℤ}$ is formalized as a *filtration* (`MeasureTheory.Filtration` in `Mathlib`), i.e., an increasing family of $\text{sub-}\sigma$-algebras $ℱ _ {t-1} \subseteq ℱ _ t \subseteq ℱ$ for all $t \in ℤ$ (nestedness $ℱ _ {t-1} \subseteq ℱ _ t$ expresses that available information accumulates over time without forgetting). For an integrable random vector $Y _ t \in L^1(\Omega, ℱ, ℙ; ℝ^m)$ ($𝔼\Vert Y _ t\Vert \lt \infty$), the conditional expectation $𝔼[Y _ t \mid ℱ _ {t-1}]$ is the $ℙ$-a.s. unique $ℱ _ {t-1}$-measurable integrable random vector characterized via the Radon-Nikodym theorem (Bass (2024, Theorem 13.4); cf. `Theorem 2.13`) by $\int _ A 𝔼[Y _ t \mid ℱ _ {t-1}]\thinspace dℙ = \int _ A Y _ t\thinspace dℙ$ for every event $A \in ℱ _ {t-1}$.

**Note.** Existence of the conditional expectation given an infinite history relies on Theorem 2.13 under E&#124;Y_t&#124; < infty. Section 14.9 Conditioning on Information Sets. Source passage: Ch_14/Ch_14.md, lines 286-294, 298-315; manuscript p. 453-454.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (14.10 natural filtration and martingale)

**Depends on:** Definition (14.9 information set and conditional expectation)

**Statement.**
A MDS $e _ {t}$ is defined with respect to a specific sequence of information sets $ℱ _ {t}$. Most commonly the latter are the **natural filtration** $ℱ _ {t}=\sigma\left(e _ {t}, e _ {t-1}, \ldots\right)$ (the past history of $e _ {t}$ ) but it could be a larger information set. The only requirement is that $e _ {t}$ is adapted to $ℱ _ {t}$, meaning that $𝔼\left[e _ {t} \mid ℱ _ {t}\right]=e _ {t}$.

The term "martingale difference sequence" refers to the fact that the summed process $S _ {t}=\sum _ {j=1}^{t} e _ {j}$ is a martingale and $e _ {t}$ is its first-difference. A **martingale** $S _ {t}$ is a process which has a finite mean and $𝔼\left[S _ {t} \mid ℱ _ {t-1}\right]=S _ {t-1}$.

**Note (addendum).** Mathematical completion: For $(Y _ t) _ {t \in ℤ}$ in $ℝ^m$, the natural filtration is $ℱ _ t := \sigma(Y _ s : s \le t) \subseteq ℱ$, which automatically satisfies adaptedness ($Y _ t$ is $ℱ _ t$-measurable) and nestedness ($ℱ _ {t-1} \subseteq ℱ _ t$). A sequence $(Y _ t, ℱ _ t)$ is a *martingale* iff (i) $ℱ _ {t-1} \subseteq ℱ _ t$, (ii) $Y _ t$ is $ℱ _ t$-measurable, (iii) $𝔼\Vert Y _ t\Vert \lt \infty$ for all $t$, and (iv) $𝔼[Y _ t \mid ℱ _ {t-1}] = Y _ {t-1}$ $ℙ$-a.s.; by induction and the tower property of conditional expectation ($ℱ _ t \subseteq ℱ _ {t+h-1}$), any martingale satisfies multi-horizon forecast invariance $𝔼[Y _ {t+h} \mid ℱ _ t] = Y _ t$ $ℙ$-a.s. for all $h \ge 1$, and its first differences $e _ t := \Delta Y _ t = Y _ t - Y _ {t-1}$ form a martingale difference sequence (`Definition 14.4`).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 321-321, 329-329; manuscript p. 455.

---

### Definition 14.4

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.10 natural filtration and martingale)

**Statement.**
**Definition 14.4** The process $\left(e _ {t}, ℱ _ {t}\right)$ is a **Martingale Difference Sequence (MDS)** if $e _ {t}$ is adapted to $ℱ _ {t}, 𝔼\left\vert e _ {t}\right\vert\lt\infty$, and $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$.

**Note (addendum).** Mathematical completion: In full `Mathlib` generality (`MeasureTheory.Martingale`), a pair $(e _ t, ℱ _ t) _ {t \in ℤ}$ on $(\Omega, ℱ, ℙ)$ with $e _ t \in ℝ^m$ is a *martingale difference sequence* (MDS) with respect to $(ℱ _ t)$ iff: (1) $(ℱ _ t)$ is a filtration ($ℱ _ {t-1} \subseteq ℱ _ t \subseteq ℱ$ for all $t$), (2) $e _ t$ is adapted ($(ℱ _ t, ℬ(ℝ^m))$-measurable for all $t$), (3) $e _ t$ is integrable ($𝔼\Vert e _ t\Vert \lt \infty$ for all $t$, required so $𝔼[e _ t \mid ℱ _ {t-1}]$ exists in $L^1$), and (4) $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s. When no filtration is specified ($e _ t$ is a MDS), $ℱ _ t$ defaults to the natural filtration $ℱ _ t^e := \sigma(e _ s : s \le t)$; note that by the tower property, if $(e _ t, ℱ _ t)$ is an MDS for any filtration $(ℱ _ t)$ to which $e _ t$ is adapted, then $ℱ _ {t-1}^e \subseteq ℱ _ {t-1}$ implies $𝔼[e _ t \mid ℱ _ {t-1}^e] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}] \mid ℱ _ {t-1}^e] = 0$ $ℙ$-a.s., so $e _ t$ is automatically an MDS with respect to its natural filtration as well.

**Note.** Iterated expectations implies E[e_t] = 0 for any MDS. Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 323-323; manuscript p. 455.

---

### Theorem 14.10

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Regime.** martingale difference sequence (e_t, F_t) with E[e_t^2] < infty

**Delivers.** serial uncorrelatedness cov(e_t, e\_{t-k}) = 0 for all k > 0

**Statement.**
**Theorem 14.10** If $\left(e _ {t}, ℱ _ {t}\right)$ is a MDS and $𝔼\left[e _ {t}^{2}\right]\lt\infty$ then $e _ {t}$ is serially uncorrelated.

**Proof.**
An important property of a square integrable MDS is that it is serially uncorrelated. To see this, observe that by iterated expectations, the conditioning theorem, and the definition of a MDS, for $k\gt0$,

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right) & =𝔼\left[e _ {t} e _ {t-k}\right] \cr
    & =𝔼\left[𝔼\left[e _ {t} e _ {t-k} \mid ℱ _ {t-1}\right]\right] \cr
    & =𝔼\left[𝔼\left[e _ {t} \mid ℱ _ {t-1}\right] e _ {t-k}\right] \cr
    & =𝔼\left[0 e _ {t-k}\right] \cr
    & =0 .
    \end{aligned}
$$

Thus the autocovariances and autocorrelations are zero.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.10): Both claims require exact integrability hypotheses in Lean 4. For `Theorem 14.10`(1), assuming $(e _ t, ℱ _ t)$ is an MDS in $ℝ^m$ (`Definition 14.4`, so $𝔼\Vert e _ t\Vert \lt \infty$ already holds), the law of iterated expectations gives $𝔼[e _ t] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}]] = 𝔼[0] = 0$. For `Theorem 14.10`(2), $𝔼[e _ t e _ {t-k}']$ is well-defined in $L^1$ for all $k \ge 1$ under the stated hypothesis $𝔼\Vert e _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ because by Cauchy-Schwarz $𝔼\Vert e _ t e _ {t-k}'\Vert _ F = 𝔼[\Vert e _ t\Vert\thinspace\Vert e _ {t-k}\Vert] \le (𝔼\Vert e _ t\Vert^2)^{1/2}(𝔼\Vert e _ {t-k}\Vert^2)^{1/2} \lt \infty$; then for every $k \ge 1$, nestedness of the filtration gives $ℱ _ {t-k} \subseteq ℱ _ {t-1}$, so $e _ {t-k}$ is $ℱ _ {t-1}$-measurable, and pulling $e _ {t-k}'$ through $𝔼[\cdot \mid ℱ _ {t-1}]$ (justified in $L^1$ since $𝔼[\Vert e _ t\Vert\thinspace\Vert e _ {t-k}\Vert] \lt \infty$) yields $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 𝔼[e _ t e _ {t-k}'] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}]e _ {t-k}'] = 𝔼[0 \cdot e _ {t-k}'] = 𝟎 _ {m \times m}$ (and for $k \le -1$, $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = \mathop{\mathrm{cov}}\nolimits(e _ {t+\vert k\vert}, e _ t)' = 𝟎 _ {m \times m}$). Without $𝔼\Vert e _ t\Vert^2 \lt \infty$, `Theorem 14.10`(2) fails to type-check: if $e _ t$ are i.i.d. symmetric $\text{Student-}t$ with ${1.5}$ degrees of freedom, $(e _ t)$ is an MDS ($𝔼\vert e _ t\vert \lt \infty$, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$) yet $\mathop{\mathrm{var}}\nolimits[e _ t] = \infty$.

**Note.** Derived in the running text of Section 14.10 preceding the theorem box. Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 387-387; proof lines 357-369; manuscript p. 456.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MartingaleDifferences.lean#L29-L48). Also: [`theorem_14_10_covariance`](../../../lean/Hansen_METRICS/Ch14/MartingaleDifferences.lean#L50-L69)

---

### Definition 14.5

**Depends on:** Definition 14.4

**Statement.**
**Definition 14.5** The MDS $\left(e _ {t}, ℱ _ {t}\right)$ is a **Homoskedastic Martingale Difference Sequence** if $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness of a conditionally homoskedastic MDS $(e _ t, ℱ _ t)$ in $ℝ^m$ requires square-integrability $𝔼\Vert e _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ in addition to `Definition 14.4` ($ℱ _ {t-1} \subseteq ℱ _ t$, $e _ t$ $ℱ _ t$-measurable, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s.), together with existence of a non-random constant matrix $\Sigma \in ℝ^{m \times m}$ (automatically symmetric positive semidefinite since $v'\Sigma v = 𝔼[(v'e _ t)^2 \mid ℱ _ {t-1}] \ge 0$ $ℙ$-a.s. and taking expectations gives $v'\Sigma v = 𝔼[(v'e _ t)^2] \ge 0$) such that $𝔼[e _ t e _ t' \mid ℱ _ {t-1}] = \Sigma$ $ℙ$-a.s. for all $t$; by `Theorem 14.10`, every conditionally homoskedastic MDS is automatically covariance-stationary weak white noise (`Definition 14.6` / `Definition 15.1`).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 391-391; manuscript p. 456.

---

### Definition (14.10 conditional heteroskedasticity and conditional variance)

**Depends on:** Definition 14.4

**Statement.**
As we mentioned above, the definition of a MDS $e _ {t}$ allows for **conditional heteroskedasticity**, meaning that the **conditional variance** $\sigma _ {t}^{2}=𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]$ may be time-varying. In financial econometrics there are many models for conditional heteroskedasticity, including autoregressive conditional heteroskedasticity (ARCH), generalized ARCH (GARCH), and stochastic volatility. A good reference for this class of models is Campbell, Lo, and MacKinlay (1997).

**Note (addendum).** Mathematical completion: Writing the $\mathop{\mathrm{GARCH}}\nolimits(1, 1)$ recursion (14.12)–(14.13) of Engle (1982, Equation 1) and Bollerslev (1986, Equation 1)–(3) in standard multiplicative innovation form $e _ t = \sigma _ t z _ t$ with $z _ t \stackrel{\text{i.i.d.}}{\sim} (0, 1)$ ($\sigma _ t := \sqrt{\sigma _ t^2} \ge 0$ $ℱ _ {t-1}$-measurable, $ℱ _ {t-1} = \sigma(z _ {t-1}, z _ {t-2}, \dots){}$) and $\sigma _ t^2 = \omega + \alpha _ 1 e _ {t-1}^2 + \beta _ 1 \sigma _ {t-1}^2 = \omega + (\alpha _ 1 z _ {t-1}^2 + \beta _ 1)\sigma _ {t-1}^2$, positivity $\sigma _ t^2 \gt 0$ $ℙ$-a.s. holds under ${\omega \gt 0}$, $\alpha _ 1 \ge 0$, $\beta _ 1 \ge 0$. Strict and covariance stationarity differ sharply here: (1) *Covariance stationarity* (Bollerslev (1986, Theorem 1)): a causal covariance-stationary solution with $𝔼[e _ t^2] \lt \infty$ exists if and only if $\alpha _ 1 + \beta _ 1 \lt 1$, in which case $\mathop{\mathrm{var}}\nolimits[e _ t] = 𝔼[\sigma _ t^2] = \frac{\omega}{1 - \alpha _ 1 - \beta _ 1}$ and $(e _ t, ℱ _ t)$ is a conditionally heteroskedastic MDS (`Definition 14.4`); for finite fourth moment $𝔼[e _ t^4] \lt \infty$ (needed in `Theorem 14.30` and `Exercise 14.4`) under $z _ t \sim \mathrm{N}(0, 1)$ ($𝔼[z _ t^4] = 3$), Bollerslev (1986, Theorem 2) and Engle (1982, Theorem 2) show $𝔼[e _ t^4] \lt \infty \iff 3\alpha _ 1^2 + 2\alpha _ 1\beta _ 1 + \beta _ 1^2 \lt 1$ (reducing to $3\alpha _ 1^2 \lt 1$, i.e. $\alpha _ 1 \lt 1/\sqrt{3} \approx 0.577$, for $\mathop{\mathrm{ARCH}}\nolimits(1)$ where $\beta _ 1 = 0$, with $𝔼[e _ t^4] = \frac{3\omega^2(1 + \alpha _ 1)}{(1 - \alpha _ 1)(1 - 3\alpha _ 1^2)}$). (2) *Strict stationarity and ergodicity* (Nelson (1990, Theorem 2)): unrolling the random-coefficient affine recursion yields $\sigma _ t^2 = \omega\big(1 + \sum _ {k=1}^\infty \prod _ {j=1}^k (\alpha _ 1 z _ {t-j}^2 + \beta _ 1)\big)$, which converges $ℙ$-a.s. to a unique strictly stationary ergodic solution (assuming $ℙ(\alpha _ 1 z _ 0^2 + \beta _ 1 = 0) \lt 1$) if and only if the top Lyapunov exponent is strictly negative, $\gamma := 𝔼[\log(\alpha _ 1 z _ 0^2 + \beta _ 1)] \lt 0$; remarkably, at the integrated $\mathop{\mathrm{IGARCH}}\nolimits(1, 1)$ boundary $\alpha _ 1 + \beta _ 1 = 1$ with $\alpha _ 1 \gt 0$ and non-degenerate $z _ 0^2$, strict concavity of $\log$ and Jensen's inequality give $𝔼[\log(\alpha _ 1 z _ 0^2 + \beta _ 1)] \lt \log(\alpha _ 1 𝔼[z _ 0^2] + \beta _ 1) = \log(1) = 0$, so $\mathop{\mathrm{IGARCH}}\nolimits(1, 1)$ IS strictly stationary and ergodic (`Theorem 14.5`) despite having infinite unconditional variance $𝔼[e _ t^2] = \infty$!

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 408-408; manuscript p. 456.

**Note (references).** (1) Bollerslev, Tim (1986): “Generalized autoregressive conditional heteroskedasticity,” *Journal of Econometrics*, 31, 307-327. · [DOI 10.1016/0304-4076(86)90063-1](https://doi.org/10.1016/0304-4076%2886%2990063-1) (2) Campbell, John Y., Andrew W. Lo, and A. Craig MacKinlay (1997): *The Econometrics of Financial Markets*, Princeton University Press. · [DOI 10.1515/9781400830213](https://doi.org/10.1515/9781400830213) (3) Engle, Robert F. (1982): “Autoregressive conditional heteroscedasticity with estimates of the variance of United Kingdom inflation,” *Econometrica*, 50, 987-1007. · [DOI 10.2307/1912773](https://doi.org/10.2307/1912773) (4) Nelson, Daniel B. (1990): “Stationarity and persistence in the GARCH(1,1) model,” *Econometric Theory*, 6, 318-334. · [DOI 10.1017/s0266466600005296](https://doi.org/10.1017/s0266466600005296)

---

### Definition (14.11 normalized sample mean)

**Depends on:** none

**Statement.**
We are interested in an asymptotic approximation for the distribution of the normalized sample mean

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

where $u _ {t}$ is mean zero with variance $𝔼\left[u _ {t} u _ {t}^{\prime}\right]=\Sigma\lt\infty$. In this section we present a CLT for the case where $u _ {t}$ is a martingale difference sequence.

**Note (addendum).** Mathematical completion: For $u _ t \in ℝ^m$ with $𝔼[u _ t] = 0$ and $𝔼\Vert u _ t\Vert^2 \lt \infty$, the normalized partial sum $Z _ n = n^{-1/2}\sum _ {t=1}^n u _ t = \sqrt{n}\bar{u} _ n$ has exact finite-sample mean $𝔼[Z _ n] = 0$ and covariance matrix $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n 𝔼[u _ t u _ s']$; when $(u _ t, ℱ _ t)$ is an MDS (`Definition 14.4`), `Theorem 14.10`(2) annihilates all off-diagonal cross-terms $t \ne s$, simplifying $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n 𝔼[u _ t u _ t']$ (and $\mathop{\mathrm{var}}\nolimits[Z _ n] = \Sigma$ identically for all $n \ge 1$ if $𝔼[u _ t u _ t'] = \Sigma$ is constant across $t$).

**Note.** Section 14.11 CLT for Martingale Differences. Source passage: Ch_14/Ch_14.md, lines 412-418; manuscript p. 457.

---

### Theorem 14.11

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition 14.4, Definition (14.11 normalized sample mean), Theorem 14.9, hansen_2022_probabilitystatistics :: Theorem 8.4

**Regime.** strictly stationary and ergodic vector martingale difference sequence u_t with E[u_t u_t'] = Sigma < infty

**Delivers.** asymptotic normality S_n = n^{-1/2} sum\_{t=1}^n u_t ->\_d N(0, Sigma)

**Statement.**
**Theorem 14.11 MDS CLT** If $u _ {t}$ is a strictly stationary and ergodic martingale difference sequence and $𝔼\left[u _ {t} u _ {t}^{\prime}\right]=\Sigma\lt\infty$, then as $n \rightarrow \infty$,

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

**Referenced equations:**

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

**Proof.**
**Proof of Theorem 14.11 (sketch)** By the Cramér-Wold device (Theorem 8.4 from *Probability and Statistics for Economists*) it is sufficient to establish the result for scalar $u _ {t}$. Let $\sigma^{2}=𝔼\left[u _ {t}^{2}\right]$. By a Taylor series expansion, for $x$ small $\log (1+x) \simeq x-x^{2} / 2$. Taking exponentials and rearranging we obtain the approximation

$$
    \exp (x) \simeq(1+x) \exp \left(\frac{x^{2}}{2}\right) . \qquad (14.68)
$$

Fix $\lambda$. Define

$$
    \begin{aligned}
    T _ {j} & =\prod _ {i=1}^{j}\left(1+\frac{\lambda}{\sqrt{n}} u _ {t}\right) \cr
    V _ {n} & =\frac{1}{n} \sum _ {t=1}^{n} u _ {t}^{2} .
    \end{aligned}
$$

Since $u _ {t}$ is strictly stationary and ergodic, $V _ {n} \xrightarrow{p} \sigma^{2}$ by the Ergodic Theorem (Theorem 14.9). Since $u _ {t}$ is a MDS

$$
    𝔼\left[T _ {n}\right]=1 . \qquad (14.69)
$$

To see this, define $ℱ _ {t}=\sigma\left(\ldots, u _ {t-1}, u _ {t}\right)$. Note $T _ {j}=T _ {j-1}\left(1+\frac{\lambda}{\sqrt{n}} u _ {j}\right)$. By iterated expectations

$$
    \begin{aligned}
    𝔼\left[T _ {n}\right] & =𝔼\left[𝔼\left[T _ {n} \mid ℱ _ {n-1}\right]\right] \cr
    & =𝔼\left[T _ {n-1} 𝔼\left[\left.1+\frac{\lambda}{\sqrt{n}} u _ {n} \right\rvert\thinspace ℱ _ {n-1}\right]\right] \cr
    & =𝔼\left[T _ {n-1}\right]=\cdots=𝔼\left[T _ {1}\right] \cr
    & =1 .
    \end{aligned}
$$

This is (14.69).

The moment generating function of $S _ {n}$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(\frac{\lambda}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t}\right)\right] & =𝔼\left[\prod _ {i=1}^{n} \exp \left(\frac{\lambda}{\sqrt{n}} u _ {t}\right)\right] \cr
    & \simeq 𝔼\left[\prod _ {i=1}^{n}\left[1+\frac{\lambda}{\sqrt{n}} u _ {t}\right] \exp \left(\frac{\lambda^{2}}{2 n} u _ {t}^{2}\right)\right]  \qquad (14.70)\cr
    & =𝔼\left[T _ {n} \exp \left(\frac{\lambda^{2} V _ {n}}{2}\right)\right]
    \end{aligned}
$$

$$
    \begin{aligned}
    & \simeq 𝔼\left[T _ {n} \exp \left(\frac{\lambda^{2} \sigma^{2}}{2}\right)\right]  \qquad (14.71)\cr
    & =\exp \left(\frac{\lambda^{2} \sigma^{2}}{2}\right) .
    \end{aligned}
$$

The approximation in (14.70) is (14.68). The approximation (14.71) is $V _ {n} \xrightarrow[p]{ } \sigma^{2}$. (A rigorous justification which allows this substitution in the expectation is technical.) The final equality is (14.69). This shows that the moment generating function of $S _ {n}$ is approximately that of $\mathrm{N}\left(0, \sigma^{2}\right)$, as claimed.

The assumption that $u _ {t}$ is a MDS is critical for (14.69). $T _ {n}$ is a nonlinear function of the errors $u _ {t}$ so a white noise assumption cannot be used instead. The MDS assumption is exactly the minimal condition needed to obtain (14.69). This is why the MDS assumption cannot be easily replaced by a milder assumption such as white noise.

**Note (printed slip).** In the proof sketch, the definition of $T _ {j}$ and both products in (14.70) index the product by $i=1,\ldots,j$ (or $i=1,\ldots,n$) while writing $u _ {t}$ in the factor; read $u _ {i}$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.11): Note two crucial Lean-4 points before the proof: (i) the source's heuristic Taylor expansion of the moment generating function $𝔼[\exp(\lambda' Z _ n)]$ is not a valid general proof because $𝔼[\exp(\lambda' u _ t)]$ can be $+\infty$ for every ${\lambda \ne 0}$ (e.g., i.i.d. $\text{Student-}t(3)$ errors have $𝔼[u _ t^2] \lt \infty$ yet infinite MGF); (ii) `Theorem 14.11` requires ONLY $𝔼[u _ t \mid ℱ _ {t-1}] = 0$ and finite unconditional second moment $𝔼\Vert u _ t\Vert^2 = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$—it does NOT require conditional homoskedasticity $𝔼[u _ t u _ t' \mid ℱ _ {t-1}] = \Sigma$, so ARCH/GARCH MDS processes with $𝔼[u _ t^2] \lt \infty$ are fully covered! Also, if $(ℱ _ t)$ is an arbitrary filtration to which $u _ t$ is adapted, the tower property gives $𝔼[u _ t \mid ℱ _ {t-1}^u] = 0$ for the natural filtration $ℱ _ t^u := \sigma(u _ s : s \le t)$, allowing immediate reduction to $ℱ _ t^u$ so shifts act measurably on $(u _ t) _ {t \in ℤ}$. *Complete proof* (Billingsley (1961), Brown (1971, Theorem 2), Hall and Heyde (1980, Theorem 3.2) and Hall and Heyde (1980, Corollary 3.1), Davidson (1994, Theorem 24.3)): By the Cramér-Wold device (`hansen_2022_probabilitystatistics :: Theorem 8.4`), fix $\lambda \in ℝ^m$ and set $x _ t := \lambda' u _ t$ and $\sigma^2 := \lambda'\Sigma\lambda = 𝔼[x _ 0^2] \ge 0$. If $\sigma^2 = 0$, then $x _ t = 0$ $ℙ$-a.s. for all $t$, so $n^{-1/2}\sum _ {t=1}^n x _ t = 0 \xrightarrow{d} \mathrm{N}(0, 0)$. Assume $\sigma^2 \gt 0$; normalizing by $\sigma$, we may take $\sigma^2 = 1$, where $(x _ t) _ {t \in ℤ}$ is a scalar strictly stationary, ergodic MDS with respect to $ℱ _ t^x = \sigma(x _ s : s \le t)$ (`Theorem 14.5`) and $𝔼[x _ 0^2] = 1$. Set $X _ {n t} := n^{-1/2}x _ t$ ($1 \le t \le n$) and conditional variances $v _ t^2 := 𝔼[x _ t^2 \mid ℱ _ {t-1}^x] \in L^1$. Because $(v _ t^2) _ {t \in ℤ}$ is a measurable shift-equivariant function of $(x _ s) _ {s \lt t}$, $(v _ t^2) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`) with $𝔼[v _ 0^2] = 𝔼[x _ 0^2] = 1$, so the Ergodic Theorem (`Theorem 14.9`) gives $V _ n^2 := \sum _ {t=1}^n 𝔼[X _ {nt}^2 \mid ℱ _ {t-1}^x] = \frac{1}{n}\sum _ {t=1}^n v _ t^2 \xrightarrow{p} 1$. Next, for any ${\epsilon \gt 0}$ and any fixed threshold $K \gt 0$, for all $n \ge K^2/\epsilon^2$ we have $\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace = \lbrace\vert x _ t\vert \gt \epsilon\sqrt{n}\rbrace \subseteq \lbrace\vert x _ t\vert \gt K\rbrace$, so strict stationarity gives $\sum _ {t=1}^n 𝔼[X _ {nt}^2 \mathbb{1}\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace] = 𝔼[x _ 0^2 \mathbb{1}\lbrace\vert x _ 0\vert \gt \epsilon\sqrt{n}\rbrace] \le 𝔼[x _ 0^2 \mathbb{1}\lbrace\vert x _ 0\vert \gt K\rbrace] \to 0$ as $n \to \infty$ then $K \to \infty$ by Dominated Convergence, verifying the unconditional (and by Markov's inequality, conditional) Lindeberg condition $\sum _ {t=1}^n 𝔼[X _ {nt}^2 \mathbb{1}\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace \mid ℱ _ {t-1}^x] \xrightarrow{p} 0$, as well as $\max _ {1 \le t \le n} \vert X _ {nt}\vert \xrightarrow{p} 0$. Now apply the previsible stopping-time / characteristic-function method of Brown (1971, Theorem 2) and Hall and Heyde (1980, Theorem 3.2): fix $\tau \in ℝ \setminus \lbrace0\rbrace$ and define the previsible stopping index $\nu _ n := \max\lbrace k \in \lbrace0, \dots, n\rbrace : \sum _ {t=1}^k 𝔼[X _ {nt}^2 \mid ℱ _ {t-1}^x] \le 2\rbrace$ (since $\lbrace \sum _ {t=1}^k v _ t^2/n \le 2 \rbrace \in ℱ _ {k-1}^x$, $\mathbb{1} _ {\lbrace t \le \nu _ n\rbrace}$ is $ℱ _ {t-1}^x$-measurable, and $ℙ(\nu _ n \lt n) = ℙ(V _ n^2 \gt 2) \to 0$). Replace $X _ {n t}$ by the stopped truncated array $Y _ {nt} := X _ {nt}\mathbb{1} _ {\lbrace\vert X _ {nt}\vert \le 1\rbrace}\mathbb{1} _ {\lbrace t \le \nu _ n\rbrace}$ and recentered MDS $\widetilde{Y} _ {nt} := Y _ {nt} - 𝔼[Y _ {nt} \mid ℱ _ {t-1}^x]$: by Lindeberg's condition and $ℙ(\nu _ n \lt n) \to 0$, $\sum _ {t=1}^n (X _ {nt} - \widetilde{Y} _ {nt}) \xrightarrow{p} 0$, $\widetilde{V} _ n^2 := \sum _ {t=1}^n \widetilde{\sigma} _ {nt}^2 \xrightarrow{p} 1$ (where $\widetilde{\sigma} _ {nt}^2 := 𝔼[\widetilde{Y} _ {nt}^2 \mid ℱ _ {t-1}^x]$ satisfies $\widetilde{V} _ n^2 \le 2$ everywhere and $\max _ t \widetilde{\sigma} _ {nt}^2 \xrightarrow{p} 0$), and $\vert\widetilde{Y} _ {nt}\vert \le 2$ everywhere. Using $\vert e^{i\tau u} - (1 + i\tau u - \frac{1}{2}\tau^2 u^2)\vert \le \min(\frac{1}{6}\vert\tau u\vert^3, \tau^2 u^2)$ and taking conditional expectations given $ℱ _ {t-1}^x$ yields $\big\vert 𝔼[e^{i\tau \widetilde{Y} _ {nt}} \mid ℱ _ {t-1}^x] - (1 - \frac{1}{2}\tau^2 \widetilde{\sigma} _ {nt}^2)\big\vert \le \vert\tau\vert^3 𝔼[\vert\widetilde{Y} _ {nt}\vert^3 \mid ℱ _ {t-1}^x]$; hence setting $W _ {nk} := \prod _ {t=1}^k \exp(\frac{1}{2}\tau^2 \widetilde{\sigma} _ {nt}^2) \exp(i\tau \widetilde{Y} _ {nt})$ (bounded uniformly by $\exp(\frac{1}{2}\tau^2 \widetilde{V} _ n^2) \le e^{\tau^2}$!), telescoping $𝔼[W _ {nn} - 1] = \sum _ {k=1}^n 𝔼\big[W _ {n,k-1}\big(\exp(\frac{1}{2}\tau^2 \widetilde{\sigma} _ {nk}^2)𝔼[e^{i\tau \widetilde{Y} _ {nk}} \mid ℱ _ {k-1}^x] - 1\big)\big]$ combined with $\vert e^x(1 - x) - 1\vert \le x^2 e^x$ for $x = \frac{1}{2}\tau^2 \widetilde{\sigma} _ {nk}^2 \ge 0$ and $\sum _ {k=1}^n 𝔼\vert\widetilde{Y} _ {nk}\vert^3 \to 0$ (from Lindeberg + $\vert\widetilde{Y} _ {nk}\vert \le 2$) gives $𝔼[W _ {nn}] \to 1$. Since $\exp(\frac{1}{2}\tau^2 \widetilde{V} _ n^2) \xrightarrow{p} e^{\tau^2/2}$ and is bounded by $e^{\tau^2}$, Dominated Convergence gives $𝔼\big[(e^{\tau^2 \widetilde{V} _ n^2/2} - e^{\tau^2/2})e^{i\tau \sum _ {t=1}^n \widetilde{Y} _ {nt}}\big] \to 0$, hence $𝔼[e^{i\tau \sum _ {t=1}^n \widetilde{Y} _ {nt}}] \to e^{-\tau^2/2}$; Slutsky's theorem and Lévy's continuity theorem yield $n^{-1/2}\sum _ {t=1}^n x _ t \xrightarrow{d} \mathrm{N}(0, 1)$. Without ergodicity `Theorem 14.11` fails: if $Z \sim \mathrm{U}[1, 2]$ is independent of $\varepsilon _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $u _ t = Z\varepsilon _ t$ is a strictly stationary MDS with $𝔼[u _ t^2] = 7/3 \lt \infty$, yet $n^{-1/2}\sum _ {t=1}^n u _ t \stackrel{d}{=} Z \cdot \mathrm{N}(0, 1)$ is a non-Gaussian scale mixture! The book's reference "Theorem 25.3 of Davidson (1994)" is the truncated-kernel variance estimator in the 1994 edition; the martingale difference CLT there is Davidson (1994, Theorem 24.3).

**Note.** Section 14.47 gives a heuristic moment-generating-function sketch illustrating the role of the MDS assumption; for a complete proof the text refers to Theorem 3.2 of Hall and Heyde (1980) and Theorem 25.3 of Davidson (1994). Section 14.11 CLT for Martingale Differences. Source passage: Ch_14/Ch_14.md, lines 420-424; proof lines 2301-2354; manuscript p. 457.

**Note (references).** (1) Billingsley, Patrick (1961): “The Lindeberg-Lévy theorem for martingales,” *Proceedings of the American Mathematical Society*, 12, 788-792. · [DOI 10.1090/s0002-9939-1961-0126871-x](https://doi.org/10.1090/s0002-9939-1961-0126871-x) (2) Brown, B. M. (1971). "Martingale central limit theorems." The Annals of Mathematical Statistics, 42(1), 59-66. https://doi.org/10.1214/aoms/1177693494 — full paper (Sections 1-7). (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (5) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StationaryMDS.lean#L141-L205)

---

[Previous part](part_01.md) · [Next part](part_03.md)
