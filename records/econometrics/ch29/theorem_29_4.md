[Econometrics: records](../README.md) / [`ch29`](README.md)

### Theorem 29.4

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 Holder inequality), Theorem 29.3, Definition (29.19 linear IV model with high-dimensional instruments and Lasso IV), Definition (29.19 split-sample and cross-fit Lasso SSIV estimators), Result (Schwarz Inequality B.12)

**Regime.** Linear IV model with fixed structural dimension k, high-dimensional instruments p, Belloni-Chen-Chernozhukov-Hansen (2012) Theorem 3 conditions with &#124;&#124;Gamma&#124;&#124;\_0 (log p)/sqrt(n) -> 0 for Lasso IV (or Theorem 7 conditions with &#124;&#124;Gamma&#124;&#124;\_0 (log p)/n -> 0 for Lasso SSIV).

**Delivers.** Root-n asymptotic normality and covariance-estimator consistency for the Lasso IV and Lasso SSIV estimators.

**Statement.**
**Theorem 29.4** Under the Assumptions listed in Theorem 3 of Belloni, Chen, Chernozhukov, and Hansen (2012), including

$$
    \Vert\Gamma\Vert _ {0} \frac{\log p}{\sqrt{n}} \rightarrow 0, \qquad (29.19)
$$

then

$$
    \left(𝑸^{-1} \Omega 𝑸^{-1}\right) \sqrt{n}\left(\widehat{\beta} _ {\text {Lasso-IV }}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right) \qquad (29.20)
$$

where $𝑸=𝔼\left[W W^{\prime}\right], \Omega=𝔼\left[W W^{\prime} e^{2}\right]$, and $W=\Gamma^{\prime} Z$. Furthermore, the standard covariance matrix estimators are consistent for the asymptotic covariance matrix. The same distribution result holds for $\widehat{\beta} _ {\text {Lasso-SSIV }}$ under the assumptions listed in their Theorem 7. In particular, (29.19) is replaced by

$$
    \Vert\Gamma\Vert _ {0} \frac{\log p}{n} \rightarrow 0 . \qquad (29.21)
$$

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

$$
    \begin{aligned}
    ℙ\left[\left.\left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty}\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] & =ℙ\left[\left.\max _ {1 \leq j \leq p}\left\vert\frac{1}{n} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] \cr
    & =ℙ\left[\left.\bigcup _ {1 \leq j \leq p}\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} ℙ\left[\left.\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} 2 \exp \left(-\frac{\lambda^{2}}{16 n V _ {n j}}\right) \cr
    & \leq 2 p \exp \left(-\frac{C^{2}}{16 \bar{\sigma}^{2}} \log p\right) \cr
    & =2 p^{1-C^{2} / 16 \bar{\sigma}^{2}} . \qquad (29.30)
    \end{aligned}
$$

**Proof.**
We provide a sketch of the proof. We start with Lasso IV. First, consider the idealized estimator $\widehat{\beta}=\left(𝑾^{\prime} 𝑿\right)^{-1}\left(𝑾^{\prime} 𝒀\right)$ where $𝑾=𝒁 \Gamma$. If the distribution of $W$ does not change with $n$ (which holds when the non-zero coefficients in $\Gamma$ do not change with $n$ ) then $\widehat{\beta}$ has the asymptotic distribution (29.20) under standard assumptions. To allow the non-zero coefficients in $\Gamma$ to change with $n$, Belloni, Chen, Chernozhukov, and Hansen (2012) use a triangular array central limit theory which requires some additional technical conditions. Given this, (29.20) holds if $𝑾$ can be replaced by the predicted values $\widehat{𝑿} _ {\text {Lasso }}$ without changing (29.20). This holds if

$$
    \begin{aligned}
    & \frac{1}{n}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime} 𝑿 \underset{p}{\longrightarrow} 0  \qquad (29.35)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \frac{1}{\sqrt{n}}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime} 𝒆 \underset{p}{\longrightarrow} 0 . \qquad (29.36)
    \end{aligned}
$$

For simplicity assume that $k=1$. Theorem 29.3 shows that under the regularity conditions for the Lasso applied to the reduced form,

$$
    \left\vert\frac{1}{n}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)\right\vert=(\widehat{\Gamma}-\Gamma)^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)(\widehat{\Gamma}-\Gamma) \leq O _ {p}\left(\Vert\Gamma\Vert _ {0} \frac{\log p}{n}\right) \qquad (29.37)
$$

and

$$
    \Vert\widehat{\Gamma}-\Gamma\Vert _ {1} \leq O _ {p}\left(\Vert\Gamma\Vert _ {0} \sqrt{\frac{\log p}{n}}\right) . \qquad (29.38)
$$

Similar to (29.30), under sufficient regularity conditions

$$
    \left\Vert\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right\Vert _ {\infty}=O _ {p}(\sqrt{\log p}) . \qquad (29.39)
$$

By the Schwarz inequality and (29.37)

$$
    \begin{aligned}
    \left\vert\frac{1}{n}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime} 𝑿\right\vert & \leq\left\vert\frac{1}{n}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)\right\vert^{1 / 2}\left\vert\frac{1}{n} 𝑿^{\prime} 𝑿\right\vert^{1 / 2} \cr
    & \leq O _ {p}\left(\Vert\Gamma\Vert _ {0} \frac{\log p}{n}\right)^{1 / 2} \leq o _ {p}(1)
    \end{aligned}
$$

the final inequality under (29.19). This establishes (29.35).

By the Hölder inequality (29.2), (29.38), and (29.39),

$$
    \begin{aligned}
    \left\vert\frac{1}{\sqrt{n}}\left(\widehat{𝑿} _ {\text {Lasso }}-𝑾\right)^{\prime} 𝒆\right\vert & =\left\vert(\widehat{\Gamma}-\Gamma)^{\prime} \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right\vert \cr
    & \leq\Vert\widehat{\Gamma}-\Gamma\Vert _ {1}\left\Vert\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right\Vert _ {\infty} \cr
    & \leq O _ {p}\left(\Vert\Gamma\Vert _ {0} \sqrt{\frac{\log p}{n}}\right) O _ {p}(\sqrt{\log p}) \cr
    & =O _ {p}\left(\Vert\Gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right) \cr
    & \leq o _ {p}(1) \qquad (29.40)
    \end{aligned}
$$

the final inequality under (29.19). This establishes (29.36).

Now consider Lasso SSIV. The steps are essentially the same except for (29.40). For this we use the fact that $\widehat{\Gamma} _ {\text {Lasso }, A}$ is independent of $𝒁 _ {B}^{\prime} 𝒆 _ {B}$. Let $𝑫 _ {B}=\mathop{\mathrm{diag}}\nolimits\left(𝔼\left[e _ {i}^{2} \mid Z _ {i}\right]\right)$ for sample $B$ and assume $𝔼\left[e^{2} \mid Z\right] \leq$ $\bar{\sigma}^{2}\lt\infty$. Conditionally on $A$ and $𝒁 _ {B}$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\left.\frac{1}{\sqrt{n}}\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime}-𝑾 _ {B}\right)^{\prime} 𝒆 _ {B} \right\rvert\thinspace A, 𝒁 _ {B}\right] & =\mathop{\mathrm{var}}\nolimits\left[\left.\left(\widehat{\Gamma} _ {\text {Lasso }, A}-\Gamma\right)^{\prime} \frac{1}{\sqrt{n}} 𝒁 _ {B}^{\prime} 𝒆 _ {B} \right\rvert\thinspace A, 𝒁 _ {B}\right] \cr
    & =\left(\widehat{\Gamma} _ {\text {Lasso }, A}-\Gamma\right)^{\prime} \frac{1}{n} 𝒁 _ {B}^{\prime} 𝑫 𝒁 _ {B}\left(\widehat{\Gamma} _ {\text {Lasso }, A}-\Gamma\right) \cr
    & \leq \bar{\sigma}^{2}\left(\widehat{\Gamma} _ {\text {Lasso }, A}-\Gamma\right)^{\prime} \frac{1}{n} 𝒁 _ {B}^{\prime} 𝒁 _ {B}\left(\widehat{\Gamma} _ {\text {Lasso }, A}-\Gamma\right) \cr
    & =O _ {p}\left(\Vert\Gamma\Vert _ {0} \frac{\log p}{n}\right) \cr
    & \leq o _ {p}(1)
    \end{aligned}
$$

the final bounds by (29.37) and (29.21). Thus $n^{-1 / 2}\left(\widehat{𝑿} _ {\text {Lasso, } B}^{\prime}-𝑾 _ {B}\right)^{\prime} 𝒆 _ {B} \xrightarrow[p]{ } 0$ as needed.

**Note (printed slip).** In (29.20), the normalizing matrix factor prints $\left(𝑸^{-1} \Omega 𝑸^{-1}\right)$ without the inverse square-root exponent; since $𝑸^{-1} \Omega 𝑸^{-1}$ is the asymptotic covariance matrix of $\sqrt{n}\left(\widehat{\beta} _ {\text{Lasso-IV}}-\beta\right)$, read $\left(𝑸^{-1} \Omega 𝑸^{-1}\right)^{-1/2} \sqrt{n}\left(\widehat{\beta} _ {\text{Lasso-IV}}-\beta\right) \xrightarrow{d} \mathrm{N}\left(0, 𝑰 _ {k}\right)$.

**Note (printed slip).** In the Lasso SSIV conditional variance display and final sentence of the proof, $\left(\widehat{𝑿} _ {\text{Lasso}, B}^{\prime}-𝑾 _ {B}\right)^{\prime} 𝒆 _ {B}$ carries an extraneous transpose prime on $\widehat{𝑿} _ {\text{Lasso}, B}$ (read $\left(\widehat{𝑿} _ {\text{Lasso}, B}-𝑾 _ {B}\right)^{\prime} 𝒆 _ {B}$), and the second line of that display writes $𝑫$ for $𝑫 _ {B}$.

**Note (addendum).** Mathematical completion (full regularity conditions, multi-regressor $k \ge 1$ completion, SSIV out-of-sample Gram step, and covariance consistency): Correcting $(𝑸^{-1}\Omega 𝑸^{-1})$ to $(𝑸^{-1}\Omega 𝑸^{-1})^{-1/2}$ in (29.20) and dropping the stray transpose on $\widehat{𝑿} _ {\mathrm{Lasso},B}$ in the SSIV display: (1) *Exact hypotheses* (Belloni, Chen, Chernozhukov, and Hansen (2012, Theorem 3) and Belloni, Chen, Chernozhukov, and Hansen (2012, Theorem 7)): Assume an i.i.d. triangular array $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$ ($𝔼[e _ {i} \mid Z _ {i}] = 0$), $X _ {i} = \Gamma^{\prime}Z _ {i} + U _ {i}$ ($𝔼[U _ {i} \mid Z _ {i}] = 0$, $\Gamma = [\gamma _ {1}, \dots, \gamma _ {k}] \in ℝ^{p \times k}$ with fixed $k \ge 1$ and $\Vert\Gamma\Vert _ {0} := \sum _ {\ell=1}^{k}\Vert\gamma _ {\ell}\Vert _ {0}$), strong optimal-instrument identification $0 \lt c _ {\min} \le \lambda _ {\min}(𝑸) \le \lambda _ {\max}(𝑸) \le c _ {\max} \lt \infty$ and $0 \lt c _ {\min} \le \lambda _ {\min}(\Omega) \le \lambda _ {\max}(\Omega) \le c _ {\max} \lt \infty$ ($W _ {i} = \Gamma^{\prime}Z _ {i}$), uniform conditional variance and Lyapunov bounds $𝔼[e _ {i}^{2} + \Vert U _ {i}\Vert _ {2}^{2} \mid Z _ {i}] \le \bar{\sigma}^{2} \lt \infty$ and $𝔼[\vert e _ {i}\vert^{2+\delta} + \Vert W _ {i}\Vert _ {2}^{2+\delta}(1 + \vert e _ {i}\vert^{2+\delta}) + \Vert X _ {i}\Vert _ {2}^{4}] \le C \lt \infty$ (${\delta \gt 0}$), Restricted/Sparse Eigenvalues (`Assumption 29.1`) on $n^{-1}𝒁^{\prime}𝒁$, and self-normalized/Gaussian tail conditions delivering (29.37)–(29.39). Strong identification $\lambda _ {\min}(𝑸) \ge c _ {\min} \gt 0$ cannot be dropped: if $\Gamma = 0$, $𝑸 = 0$ is singular and $\beta$ is unidentified. (2) *General* $k \ge 1$ *completion of Lasso IV*: Write $\sqrt{n}(\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}} - \beta) = (n^{-1}\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿)^{-1}(n^{-1/2}\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝒆)$. Since $𝑿 = 𝑾 + 𝑼$ with $𝔼[W _ {i}U _ {i}^{\prime}] = 𝔼[\Gamma^{\prime}Z _ {i}𝔼[U _ {i}^{\prime} \mid Z _ {i}]] = 𝟎$, the triangular-array WLLN gives $n^{-1}𝑾^{\prime}𝑿 = 𝑸 + o _ {p}(1)$, and for each entry $(\ell, m) \in \lbrace1, \dots, k\rbrace^{2}$, Cauchy–Schwarz and (29.37) yield $\vert n^{-1}((\widehat{𝑿} _ {\mathrm{Lasso}} - 𝑾)^{\prime}𝑿) _ {\ell m}\vert \le \bigl((\widehat{\gamma} _ {\ell} - \gamma _ {\ell})^{\prime}(n^{-1}𝒁^{\prime}𝒁)(\widehat{\gamma} _ {\ell} - \gamma _ {\ell})\bigr)^{1/2}(n^{-1}\sum _ {i=1}^{n}X _ {mi}^{2})^{1/2} = O _ {p}((\Vert\Gamma\Vert _ {0}(\log p)/n)^{1/2}) = o _ {p}(1)$ (requiring only (29.21), weaker than (29.19)), so $n^{-1}\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿 = 𝑸 + o _ {p}(1)$ is invertible w.p.a. 1. For the numerator, Lyapunov's condition and the multivariate Lindeberg CLT (`hansen_2022_probabilitystatistics :: Theorem 9.3`) give $\Omega^{-1/2}n^{-1/2}𝑾^{\prime}𝒆 \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$, while for each $\ell = 1, \dots, k$, (29.2), (29.38), and (29.39) give $\vert n^{-1/2}(\widehat{\gamma} _ {\ell} - \gamma _ {\ell})^{\prime}𝒁^{\prime}𝒆\vert \le \Vert\widehat{\gamma} _ {\ell} - \gamma _ {\ell}\Vert _ {1}\Vert n^{-1/2}𝒁^{\prime}𝒆\Vert _ {\infty} = O _ {p}(\Vert\Gamma\Vert _ {0}(\log p)/\sqrt{n}) = o _ {p}(1)$ under (29.19), so `Theorem 6.7` (Slutsky) yields $(𝑸^{-1}\Omega 𝑸^{-1})^{-1/2}\sqrt{n}(\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$. (3) *SSIV out-of-sample Gram step*: In the SSIV conditional variance bound $(\widehat{\Gamma} _ {\mathrm{Lasso},A} - \Gamma)^{\prime}(n^{-1}𝒁 _ {B}^{\prime}𝒁 _ {B})(\widehat{\Gamma} _ {\mathrm{Lasso},A} - \Gamma)$, note that `Theorem 29.3` on sample $A$ directly bounds the *in-sample* form with $n^{-1}𝒁 _ {A}^{\prime}𝒁 _ {A}$; passing to $n^{-1}𝒁 _ {B}^{\prime}𝒁 _ {B}$ (or conditioning solely on $A$ via $𝔼[\Vert n^{-1/2}(\widehat{\Gamma} _ {\mathrm{Lasso},A} - \Gamma)^{\prime}𝒁 _ {B}^{\prime}𝒆 _ {B}\Vert _ {2}^{2} \mid A] \le \bar{\sigma}^{2}\lambda _ {\max}(𝔼[Z _ {i}Z _ {i}^{\prime}])\sum _ {\ell=1}^{k}\Vert\widehat{\gamma} _ {\ell,A} - \gamma _ {\ell}\Vert _ {2}^{2} = O _ {p}(\Vert\Gamma\Vert _ {0}(\log p)/n) = o _ {p}(1)$ under (29.21)) requires bounded sparse eigenvalues on $n^{-1}𝒁 _ {B}^{\prime}𝒁 _ {B}$ (or $\lambda _ {\max}(𝔼[Z _ {i}Z _ {i}^{\prime}]) \le C _ {Z} \lt \infty$), after which conditional Markov's inequality (`Chernozhukov et al. (2018, Lemma 6.1)`) and symmetric averaging across $A$ and $B$ yield the same $\mathrm{N}(0, 𝑰 _ {k})$ limit under (29.21). (4) *Covariance consistency*: With $\widehat{e} _ {i} := Y _ {i} - X _ {i}^{\prime}\widehat{\beta} = e _ {i} - X _ {i}^{\prime}(\widehat{\beta} - \beta)$, $\widehat{𝑸} := n^{-1}\widehat{𝑿}^{\prime}𝑿 = 𝑸 + o _ {p}(1)$, and $\widehat{\Omega} := n^{-1}\sum _ {i=1}^{n}\widehat{X} _ {i}\widehat{X} _ {i}^{\prime}\widehat{e} _ {i}^{2}$, decomposing $\widehat{X} _ {i}\widehat{e} _ {i} = W _ {i}e _ {i} + (\widehat{X} _ {i} - W _ {i})e _ {i} - \widehat{X} _ {i}X _ {i}^{\prime}(\widehat{\beta} - \beta)$ under $𝔼[e _ {i}^{4} \mid Z _ {i}] \le C$ and $\Vert\widehat{\beta} - \beta\Vert _ {2} = O _ {p}(n^{-1/2})$ gives $n^{-1}\sum _ {i=1}^{n}\Vert\widehat{X} _ {i}\widehat{e} _ {i} - W _ {i}e _ {i}\Vert _ {2}^{2} = o _ {p}(1)$, hence $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{𝑸}^{-1}\widehat{\Omega}(\widehat{𝑸}^{\prime})^{-1} \xrightarrow{p} 𝑸^{-1}\Omega 𝑸^{-1}$.

**Note.** Section 29.23 provides a proof sketch for $k=1$, citing Belloni, Chen, Chernozhukov, and Hansen (2012) for the full triangular-array conditions. Section 29.19 Lasso IV. Source passage: Ch_29/Ch_29.md, lines 739-755; proof lines 1108-1177; manuscript p. 945.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626) (2) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626) (3) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/IVAsymptotics.lean#L53-L123). Proved: the normal limit, once the estimator is written as a score plus a vanishing remainder and the limiting score variance is positive. Not proved: that the estimator has this form, which is where the sparsity rates and the split-sample conditions enter, and the consistency of the covariance estimator.
