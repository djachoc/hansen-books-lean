[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 5 of 6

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

---

### Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Depends on:** none

**Statement.**
Consider the linear model

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

where $Y$ and $D$ are scalar and $X$ is $p \times 1$. The variable $D$ is the main focus of the regression; the variable $X$ are controls. The goal is inference on $\theta$.

Belloni, Chernozhukov, and Hansen (2014b) deduce that improved coverage accuracy can be achieved if the variable $X$ is included in the regression (29.22) whenever $X$ and $D$ are correlated. This gives rise to the practical suggestion to perform what they call **double-selection**. We start by specifying an auxiliary equation for $D$ :

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

Substituting (29.23) into (29.22) we obtain a reduced form for $Y$ :

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

where $\eta=\beta+\gamma \theta$ and $U=e+V \theta$. The proposed double-selection algorithm applies model selection (e.g., Lasso selection) separately to equations (29.23) and (29.24), takes the union of the selected regressors, and then estimates (29.22) by least squares using the selected regressors. This method ensures that a variable $X$ is included if it is relevant for the regression (29.22) or if it is correlated with $D$.

**Note (addendum).** Mathematical completion: Assuming $𝔼[\vert Y\vert + \vert D\vert + \Vert X\Vert _ {2}] \lt \infty$, the conditional-mean reduced form $𝔼[U \mid X] = 0$ in (29.24) follows from (29.22)–(29.23) via the tower property $𝔼[e \mid X] = 𝔼[𝔼[e \mid D, X] \mid X] = 0$ a.s., giving $𝔼[U \mid X] = 𝔼[e \mid X] + \theta 𝔼[V \mid X] = 0$ a.s. (and if (29.23) holds only as a linear projection $𝔼[X V] = 0$, then (29.24) holds as a linear projection $𝔼[X U] = 0$). To see explicitly why naive single-equation Post-Lasso on (29.22) (penalizing $\beta$ only) fails uniform $\sqrt{n}$-inference (Leeb and Pötscher (2005); Belloni, Chernozhukov, and Hansen (2014b, Section 2.1)): consider orthonormal $n^{-1}𝑿^{\prime}𝑿 = 𝑰 _ {p}$ and a confounder $X _ {1}$ with strong treatment correlation $\gamma _ {1} \ne 0$ ($\vert\gamma _ {1}\vert \asymp 1$) and local-to-zero outcome effect $\beta _ {1} = c _ {1}/\sqrt{n}$ ($0 \lt \vert c _ {1}\vert \ll \sqrt{\log p}$), with $\beta _ {j} = \gamma _ {j} = 0$ for $j \ge 2$. Under $\lambda \asymp \sqrt{n\log p}$, single-equation Lasso of $Y$ on $(D, X)$ sets $\widehat{\beta} _ {1} = 0$ w.p.a. 1 because $\vert\beta _ {1}\vert = \vert c _ {1}\vert/\sqrt{n} \ll \sqrt{(\log p)/n}$, so naive Post-Lasso regresses $Y$ on $D$ alone and yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{naive}} - \theta) = (n^{-1}𝑫^{\prime}𝑫)^{-1}\bigl(n^{-1/2}𝑫^{\prime}𝒆 + c _ {1}(n^{-1}𝑫^{\prime}𝑿 _ {1})\bigr) \xrightarrow{d} \mathrm{N}\bigl(\frac{\gamma _ {1}c _ {1}}{\gamma _ {1}^{2} + 𝔼[V^{2}]},\thinspace \frac{𝔼[D^{2}e^{2}]}{(\gamma _ {1}^{2} + 𝔼[V^{2}])^{2}}\bigr)$—a non-vanishing $O(1)$ omitted-variable bias! Double selection eliminates this bias because Step 1 regresses $D$ on $X$, where $\vert\gamma _ {1}\vert \asymp 1 \gg \sqrt{(\log p)/n}$ selects $X _ {1}$ w.p.a. 1.

**Note.** Section 29.20 Double Selection Lasso. Source passage: Ch_29/Ch_29.md, lines 773-782, 786-804; manuscript p. 946.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, and Christian B. Hansen (2014b): “Inference on treatment effects after selection among high-dimensional controls,” *Review of Economic Studies*, 81, 608-650. · [DOI 10.1093/restud/rdt044](https://doi.org/10.1093/restud/rdt044) (2) Leeb, Hannes and Benedikt M. Pötscher (2005): “Model selection and inference: Facts and fiction,” *Econometric Theory*, 21, 21-59. · [DOI 10.1017/s0266466605050036](https://doi.org/10.1017/s0266466605050036)

---

### Procedure (29.20 double-selection Lasso estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
The double-selection estimator as recommended by Belloni, Chernozhukov, and Hansen (2014b) is:

1. Estimate (29.23) by Lasso. Let $X _ {1}$ be the selected variables from $X$.
2. Estimate (29.24) by Lasso. Let $X _ {2}$ be the selected variables from $X$.
3. Let $\widetilde{X}=X _ {1} \cup X _ {2}$ be the union of the variables in $X _ {1}$ and $X _ {2}$.
4. Regress $Y$ on $(D, \widetilde{X})$ to obtain the double-selection coefficient estimate $\widehat{\theta} _ {\mathrm{DS}}$.
5. Calculate a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{DS}}$.

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Let $\widehat{S} _ {1} := \mathop{\mathrm{supp}}\nolimits(\widehat{\gamma} _ {\mathrm{Lasso}})$, $\widehat{S} _ {2} := \mathop{\mathrm{supp}}\nolimits(\widehat{\eta} _ {\mathrm{Lasso}})$, and $\widehat{S} := \widehat{S} _ {1} \cup \widehat{S} _ {2}$ ($\widetilde{𝑿} = 𝑿 _ {\widehat{S}}$). Step 4 is uniquely defined whenever $[D, \widetilde{X}]$ has full column rank $1 + \vert\widehat{S}\vert \le n$; more generally, defining the orthogonal residual projection $𝑴 _ {\widehat{S}} := 𝑰 _ {n} - \widetilde{𝑿}\widetilde{𝑿}^{\dagger}$, Frisch–Waugh–Lovell (`Theorem 3.4`) gives $\widehat{\theta} _ {\mathrm{DS}} = (𝑫^{\prime}𝑴 _ {\widehat{S}}𝑫)^{-1}(𝑫^{\prime}𝑴 _ {\widehat{S}}𝒀)$ whenever $𝑴 _ {\widehat{S}}𝑫 \ne 𝟎$. Substituting $𝒀 = 𝑫\theta + 𝑿\beta + 𝒆$ and $𝑫 = 𝑿\gamma + 𝑽$ yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{DS}} - \theta) = (n^{-1}𝑫^{\prime}𝑴 _ {\widehat{S}}𝑫)^{-1}\bigl(n^{-1/2}𝑽^{\prime}𝒆 - n^{-1/2}𝑽^{\prime}𝑷 _ {\widehat{S}}𝒆 + n^{-1/2}(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}𝒆 + n^{-1/2}𝑽^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta) + n^{-1/2}(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta)\bigr)$. Because $\widehat{S} _ {1} \subseteq \widehat{S}$ and $\widehat{S} _ {2} \subseteq \widehat{S}$, orthogonal-projection monotonicity guarantees both $\Vert 𝑴 _ {\widehat{S}}𝑿\gamma\Vert _ {2} \le \Vert 𝑴 _ {\widehat{S} _ {1}}𝑿\gamma\Vert _ {2} \le \Vert 𝑿(\widehat{\gamma} - \gamma)\Vert _ {2}$ and $\Vert 𝑴 _ {\widehat{S}}𝑿\beta\Vert _ {2} = \Vert 𝑴 _ {\widehat{S}}𝑿(\eta - \gamma\theta)\Vert _ {2} \le \Vert 𝑿(\widehat{\eta} - \eta)\Vert _ {2} + \vert\theta\vert\thinspace\Vert 𝑿(\widehat{\gamma} - \gamma)\Vert _ {2}$. Under approximate sparsity of (29.22)–(29.23), Sparse Eigenvalues (giving $\vert\widehat{S}\vert = O _ {p}(s)$ with $s := s _ {\beta} + s _ {\gamma}$), $𝔼[V^{2}] \ge c \gt 0$, heteroskedastic Lasso penalty loadings, and $s^{2}(\log(p \vee n))^{2}/n \to 0$ (or $s\log(p \vee n)/\sqrt{n} \to 0$ in the exact-sparsity Gaussian setting), Belloni, Chernozhukov, and Hansen (2014b, Theorem 1) prove $n^{-1/2}\vert(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta)\vert = O _ {p}(s(\log p)/\sqrt{n}) = o _ {p}(1)$ and $\vert n^{-1/2}𝑽^{\prime}𝑷 _ {\widehat{S}}𝒆\vert \le \vert\widehat{S}\vert\thinspace\Vert n^{-1/2}𝑿^{\prime}(𝑽 \odot 𝒆)\Vert _ {\infty}/\lambda _ {\min}(𝑸 _ {\widehat{S}}) = O _ {p}(s(\log p)/\sqrt{n}) = o _ {p}(1)$, delivering $\sqrt{n}(\widehat{\theta} _ {\mathrm{DS}} - \theta) \xrightarrow{d} \mathrm{N}(0, (𝔼[V^{2}])^{-2}𝔼[V^{2}e^{2}])$ uniformly over approximately sparse laws.

**Note.** Belloni, Chernozhukov, and Hansen (2014b) establish asymptotic normality of $\widehat{\theta} _ {\mathrm{DS}}$ and its heteroskedasticity-robust t-ratio under approximate sparsity of (29.22) and (29.23). Section 29.20 Double Selection Lasso. Source passage: Ch_29/Ch_29.md, lines 806-812; manuscript p. 946.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, and Christian B. Hansen (2014b): “Inference on treatment effects after selection among high-dimensional controls,” *Review of Economic Studies*, 81, 608-650. · [DOI 10.1093/restud/rdt044](https://doi.org/10.1093/restud/rdt044)

---

### Definition (29.21 partialing-out equation)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
A potential improvement on double-selection Lasso is the **post-regularization** Lasso estimator of Chernozhukov, Hansen, and Spindler (2015), which is labeled as **partialing-out Lasso** in the Stata manual. The estimator is essentially the same as Robinson (1988) for the partially linear model (see Section 19.24) but estimated by Lasso rather than kernel regression.

We first transform the structural equation (29.22) to eliminate the high-dimensional component. Take the expected value of (29.22) conditional on $X$, and subtract from each side. This leads to the equation

$$
    Y-𝔼[Y \mid X]=(D-𝔼[D \mid X]) \theta+e .
$$

Notice that this elminates the regressor $X$ and the high-dimensional coefficient $\beta$. The models (29.23)-(29.24) specify $𝔼[Y \mid X]$ and $𝔼[D \mid X]$ as linear functions of $X$. Substituting these expressions we obtain

$$
    Y-X^{\prime} \eta=\left(D-X^{\prime} \gamma\right) \theta+e . \qquad (29.25)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[\vert Y\vert + \vert D\vert + \Vert X\Vert _ {2} + \vert e\vert] \lt \infty$, conditioning $Y = D\theta + X^{\prime}\beta + e$ on $X$ uses $\sigma(X)$-measurability of $X^{\prime}\beta$ ($𝔼[X^{\prime}\beta \mid X] = X^{\prime}\beta$) and the law of iterated expectations $𝔼[e \mid X] = 𝔼[𝔼[e \mid D, X] \mid X] = 0$ a.s. to obtain $𝔼[Y \mid X] = 𝔼[D \mid X]\theta + X^{\prime}\beta$ a.s., so subtracting from (29.22) cancels $X^{\prime}\beta$ (and more generally cancels any nonparametric nuisance $g _ {0}(X)$ in $Y = D\theta + g _ {0}(X) + e$, Robinson (1988) eq. (1.1)). Unique identification of $\theta$ from (29.25) requires $𝔼[(D - 𝔼[D \mid X])^{2}] = 𝔼[V^{2}] \gt 0$ (ruling out $D$ being a deterministic function of $X$).

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 824-836; manuscript p. 947.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

### Procedure (29.21 post-regularization Lasso estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Definition (29.21 partialing-out equation)

**Statement.**
The estimator recommended by Chernozhukov, Hansen, and Spindler (2015) is:

1. Estimate (29.23) by Lasso or post-Lasso with Lasso parameter $\lambda _ {1}$. Let $\widehat{\gamma}$ be the coefficient estimator and $\widehat{V} _ {i}=D _ {i}-X _ {i}^{\prime} \widehat{\gamma}$ the residual.
2. Estimate (29.24) by Lasso or post-Lasso with Lasso parameter $\lambda _ {2}$. Let $\widehat{\eta}$ be the coefficient estimator and $\widehat{U} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\eta}$ the residual.
3. Let $\widehat{\theta} _ {\mathrm{PR}}$ be the OLS coefficient from the regression of $\widehat{U}$ on $\widehat{V}$.
4. Calculate a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{PR}}$.

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Explicitly, Step 3 computes the no-intercept OLS estimator $\widehat{\theta} _ {\mathrm{PR}} = (\widehat{𝑽}^{\prime}\widehat{𝑽})^{-1}(\widehat{𝑽}^{\prime}\widehat{𝑼}) = (\sum _ {i=1}^{n}\widehat{V} _ {i}^{2})^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}\widehat{U} _ {i}$ (well-defined whenever $\widehat{𝑽} \ne 𝟎$, which holds w.p.a. 1 when $𝔼[V^{2}] \gt 0$), and Step 4 forms the heteroskedasticity-robust variance estimator $\widehat{V}(\widehat{\theta} _ {\mathrm{PR}}) = n^{-1}(n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2})^{-2}(n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2}\widehat{e} _ {i}^{2})$ with residuals $\widehat{e} _ {i} := \widehat{U} _ {i} - \widehat{V} _ {i}\widehat{\theta} _ {\mathrm{PR}}$ (Chernozhukov, Hansen, and Spindler (2015)). Note that if both Steps 1 and 2 were estimated by unpenalized OLS on the *same* union support $\widetilde{X} = X _ {1} \cup X _ {2}$, Frisch–Waugh–Lovell (`Theorem 3.4`) would make $\widehat{\theta} _ {\mathrm{PR}}$ algebraically identical to $\widehat{\theta} _ {\mathrm{DS}}$, whereas separate Lasso or Post-Lasso fits use distinct sparse approximations $\widehat{S} _ {1}$ and $\widehat{S} _ {2}$ for $D$ and $Y$.

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 840-845; manuscript p. 947.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022)

---

### Definition (29.21 moment condition sensitivity)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
Chernozhukov, Hansen, and Spindler (2015) introduce the following insight to understand why $\widehat{\theta} _ {\mathrm{PR}}$ may be relatively insensitive to post-model-selection. The reason why model selection invalidates inference is because when the variables $D$ and $X$ are correlated the moment condition for $\theta$ is sensitive to $\beta$. Specifically, the moment condition for $\theta$ based on (29.22) is

$$
    m(\theta, \beta)=𝔼\left[D\left(Y-D \theta-X^{\prime} \beta\right)\right]=0 .
$$

Its **sensitivity** with respect to $\beta$ is its derivative evaluated at the true coefficients

$$
    \frac{\partial}{\partial \beta} m(\theta, \beta)=-𝔼\left[D X^{\prime}\right]
$$

which is non-zero when $D$ and $X$ are correlated. This means that inclusion/exclusion of the variable $X$ has an impact on the moment condition for $\theta$ and hence its solution.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[D^{2} + Y^{2} + \max _ {1 \le j \le p}X _ {j}^{2}] \lt \infty$, Cauchy–Schwarz ensures $𝔼\vert D(Y - D\theta - X^{\prime}\beta)\vert \lt \infty$ for all $(\theta, \beta) \in ℝ \times ℝ^{p}$ and makes $m(\theta, \beta) = 𝔼[DY] - \theta 𝔼[D^{2}] - 𝔼[DX^{\prime}]\beta$ an exact affine map in $(\theta, \beta)$, so interchanging $\frac{\partial}{\partial\beta}$ with $𝔼[\cdot]$ requires no additional local domination and yields the $1 \times p$ row Jacobian $\frac{\partial}{\partial\beta^{\prime}}m(\theta, \beta) = -𝔼[DX^{\prime}]$ (written as a column or row according to matrix-derivative convention). In general infinite-dimensional nuisance spaces $T$, this derivative generalizes to the pathwise Gateaux derivative $\partial _ {\eta}𝔼[\psi(W; \theta _ {0}, \eta _ {0})][\eta - \eta _ {0}] := \frac{d}{dr}𝔼[\psi(W; \theta _ {0}, \eta _ {0} + r(\eta - \eta _ {0}))]\big\vert _ {r=0}$ (Chernozhukov et al. (2018, Definition 2.1)).

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 847-859; manuscript p. 947-948.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022) (2) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)

---

### Result (29.21 zero sensitivity of post-regularization moment)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Definition (29.21 partialing-out equation), Definition (29.21 moment condition sensitivity)

**Regime.** Linear treatment model (29.22) and auxiliary projection (29.23) with E[V &#124; X] = 0.

**Delivers.** Zero derivative (Neyman orthogonality) of the partialled-out moment condition m_PR(theta, beta) with respect to beta.

**Statement.**
In contrast, the moment condition for $\theta$ based on (29.25) is

$$
    \begin{aligned}
    m _ {\mathrm{PR}}(\theta, \beta) & =𝔼\left[\left(D-X^{\prime} \gamma\right)\left(Y-X^{\prime} \eta-\left(D-X^{\prime} \gamma\right) \theta\right)\right] \cr
    & =𝔼\left[\left(D-X^{\prime} \gamma\right)\left(Y-D \theta-X^{\prime} \beta\right)\right] .
    \end{aligned}
$$

Its **sensitivity** with respect to $\beta$ is

$$
    \frac{\partial}{\partial \beta} m _ {\mathrm{PR}}(\theta, \beta)=-𝔼\left[\left(D-X^{\prime} \gamma\right) X^{\prime}\right]=-𝔼\left[V X^{\prime}\right]=0 .
$$

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    Y-X^{\prime} \eta=\left(D-X^{\prime} \gamma\right) \theta+e . \qquad (29.25)
$$

**Proof.**
This equals zero because $V$ is a regression error as specified in (29.23) and thus uncorrelated with $X$.

**Note (addendum).** Mathematical completion (full joint Neyman orthogonality in $(\eta, \gamma)$ and quadratic bias bound): Because `Procedure (29.21 post-regularization Lasso estimator)` estimates *both* $\eta$ and $\gamma$ (rather than $\beta$ with $\gamma$ known), Neyman orthogonality (Chernozhukov et al. (2018, Definition 2.1) and Chernozhukov et al. (2018, Theorem 4.1)) must be verified jointly with respect to the full nuisance pair $\widetilde{\eta} := (\eta, \gamma) \in ℝ^{p} \times ℝ^{p}$ in the Robinson (1988) score $\psi(W; \theta, \eta, \gamma) := (D - X^{\prime}\gamma)(Y - X^{\prime}\eta - (D - X^{\prime}\gamma)\theta)$. Assuming $𝔼[Y^{2} + D^{2} + \Vert X\Vert _ {2}^{2}] \lt \infty$, let $(\theta _ {0}, \eta _ {0}, \gamma _ {0})$ denote the true parameters ($D - X^{\prime}\gamma _ {0} = V$, $Y - X^{\prime}\eta _ {0} - (D - X^{\prime}\gamma _ {0})\theta _ {0} = U - V\theta _ {0} = e$, with $𝔼[VX^{\prime}] = 0$ by (29.23) and $𝔼[eX^{\prime}] = 𝔼[𝔼[e \mid D, X]X^{\prime}] = 0$ by (29.22)). Differentiating $𝔼[\psi(W; \theta _ {0}, \eta, \gamma)]$ at $(\eta _ {0}, \gamma _ {0})$ gives both $\frac{\partial}{\partial\eta^{\prime}}𝔼[\psi(W; \theta _ {0}, \eta _ {0}, \gamma _ {0})] = -𝔼[(D - X^{\prime}\gamma _ {0})X^{\prime}] = -𝔼[VX^{\prime}] = 0$ *and* $\frac{\partial}{\partial\gamma^{\prime}}𝔼[\psi(W; \theta _ {0}, \eta _ {0}, \gamma _ {0})] = -𝔼[(Y - X^{\prime}\eta _ {0} - 2(D - X^{\prime}\gamma _ {0})\theta _ {0})X^{\prime}] = -𝔼[(e - V\theta _ {0})X^{\prime}] = 0$. Better still, for *any* perturbed $(\eta, \gamma) \in ℝ^{p} \times ℝ^{p}$, substituting $D - X^{\prime}\gamma = V - X^{\prime}(\gamma - \gamma _ {0})$ and $Y - X^{\prime}\eta - (D - X^{\prime}\gamma)\theta _ {0} = e - X^{\prime}((\eta - \eta _ {0}) - \theta _ {0}(\gamma - \gamma _ {0}))$ yields the exact finite-difference bilinear identity $𝔼[\psi(W; \theta _ {0}, \eta, \gamma)] = (\gamma - \gamma _ {0})^{\prime}𝔼[XX^{\prime}]\bigl((\eta - \eta _ {0}) - \theta _ {0}(\gamma - \gamma _ {0})\bigr)$, confirming that all first-order nuisance bias vanishes identically and only second-order product errors remain.

**Note.** The orthogonality justification immediately follows the display. Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 861-874; proof lines 876-876; manuscript p. 948.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/PostRegularization.lean#L21-L67)

---

[Previous part](part_04.md) · [Next part](part_06.md)
