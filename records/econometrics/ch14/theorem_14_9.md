[Econometrics: records](../README.md) / [`ch14`](README.md)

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
