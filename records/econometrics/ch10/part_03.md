[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 3 of 7

### Theorem 10.2

**Depends on:** Definition 10.1, Theorem 10.1, Theorem 10.20, Result (10.11 moments of the bootstrap mean)

**Regime.** Independent and uniformly integrable observations with the stated mean.

**Delivers.** Bootstrap weak law for the centered mean and convergence to the population mean.

**Statement.**
**Theorem 10.2 Bootstrap WLLN.** If $Y _ {i}$ are independent and uniformly integrable then $\bar{Y}^{\ast}-\bar{Y} \underset{p^{\ast}}{\longrightarrow} 0$ and $\bar{Y}^{\ast} \underset{p^{\ast}}{\longrightarrow} \mu=𝔼[Y]$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    𝔼^{\ast}\left[\bar{Y}^{\ast}\right]=𝔼^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} \bar{Y}=\bar{Y} . \qquad (10.12)
$$

$$
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\mathop{\mathrm{var}}\nolimits^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \widehat{\Sigma}=\frac{1}{n} \widehat{\Sigma} \qquad (10.13)
$$

**Proof.**
Fix ${\epsilon\gt0}$. By Markov's inequality (B.36), the facts (10.12) and (10.13), and finally the Marcinkiewicz WLLN (Theorem 10.20) with $r=2$ and $u _ {i}=\left\Vert Y _ {i}\right\Vert$,

$$
    \begin{aligned}
    ℙ^{\ast}\left[\left\Vert\bar{Y}^{\ast}-\bar{Y}\right\Vert\gt\epsilon\right] & \leq \epsilon^{-2} 𝔼^{\ast}\left\Vert\bar{Y}^{\ast}-\bar{Y}\right\Vert^{2} \cr
    & =\epsilon^{-2} \mathop{\mathrm{tr}}\nolimits\left(\mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]\right) \cr
    & =\epsilon^{-2} \mathop{\mathrm{tr}}\nolimits\left(\frac{1}{n} \widehat{\Sigma}\right) \cr
    & \leq \epsilon^{-2} n^{-2} \sum _ {i=1}^{n} Y _ {i}^{\prime} Y _ {i} \cr
    & \xrightarrow[p]{ } 0.
    \end{aligned}
$$

This establishes that $\bar{Y}^{\ast}-\bar{Y} \xrightarrow[p^{\ast}]{ } 0$.

Since $\bar{Y}-\mu \xrightarrow[p]{ } 0$ by the WLLN, $\bar{Y}-\mu \xrightarrow[p^{\ast}]{ } 0$ by Theorem 10.1. Since $\bar{Y}^{\ast}-\mu=\bar{Y}^{\ast}-\bar{Y}+\bar{Y}-\mu$, we deduce that $\bar{Y}^{\ast}-\mu \underset{p^{\ast}}{\longrightarrow} 0$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.2`): Two hypotheses and proof steps should be made explicit: (i) for the second conclusion $\bar{Y}^\ast \xrightarrow{p^\ast} \mu$ to hold when $Y _ 1, \dots, Y _ n \in ℝ^m$ are independent (not necessarily identically distributed) and uniformly integrable ($\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\Vert Y _ i\Vert\mathbb{1}\lbrace\Vert Y _ i\Vert \gt M\rbrace] = 0$), one must also assume a common mean $𝔼[Y _ i] = \mu$ (or $\frac{1}{n}\sum _ {i=1}^n 𝔼[Y _ i] \to \mu$); then the i.n.i.d. WLLN (Hansen and Lee (2019, Theorem 1) with $n _ g = 1$) gives $\bar{Y} - \mu \xrightarrow{p} 0$, hence $\bar{Y} - \mu \xrightarrow{p^\ast} 0$ by `Theorem 10.1`, and the conditional union bound $ℙ^\ast(\Vert\bar{Y}^\ast - \mu\Vert \gt \epsilon) \le ℙ^\ast(\Vert\bar{Y}^\ast - \bar{Y}\Vert \gt \epsilon/2) + ℙ^\ast(\Vert\bar{Y} - \mu\Vert \gt \epsilon/2) \xrightarrow{p} 0$ completes the proof; (ii) notice why conditional Chebyshev works in the first step without finite population second moments: conditional on $𝒳 _ n$, $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ is finite for every $\omega \in \Omega$ with $\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) = \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^2 - \Vert\bar{Y}\Vert^2 \le \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^2$, and applying `Theorem 10.20` with $r = 2$ and $u _ i = \Vert Y _ i\Vert$ (which is uniformly integrable) gives $n^{-2}\sum _ {i=1}^n \Vert Y _ i\Vert^2 \xrightarrow{p} 0$. Dropping integrability falsifies both conclusions: for i.i.d. standard Cauchy $Y _ i$, $n^{-1}\max _ {1 \le i \le n}\vert Y _ i\vert$ converges in distribution to a Fréchet law rather than ${0}$, and neither $\bar{Y}^\ast - \bar{Y}$ nor $\bar{Y}^\ast$ concentrates (Athreya (1987)).

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 556-556; proof lines 1661-1675; manuscript p. 272.

**Note (references).** (1) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L970-L987)

---

### Theorem 10.3

**Depends on:** Definition 10.1, Theorem 6.6

**Regime.** Bootstrap convergence in probability to a constant and continuity of the map at that constant.

**Delivers.** Convergence in bootstrap probability after continuous mapping.

**Statement.**
**Theorem 10.3 Bootstrap Continuous Mapping Theorem.** If $Z _ {n}^{\ast} \xrightarrow[p^{\ast}]{ } c$ as $n \rightarrow \infty$ and $g(\cdot)$ is continuous at $c$, then $g\left(Z _ {n}^{\ast}\right) \xrightarrow[p^{\ast}]{ } g(c)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "The proof is essentially identical to that of Theorem 6.6 so is omitted."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.3`): Let $g : ℝ^m \to ℝ^k$ be continuous at a deterministic vector $c \in ℝ^m$ (or defined on an open neighborhood $U \ni c$ with measurable extension outside $U$). Fix any ${\epsilon \gt 0}$; by continuity of $g$ at $c$, there exists ${\delta \gt 0}$ (with $B(c, \delta) \subset U$) such that $\Vert z - c\Vert \le \delta \implies \Vert g(z) - g(c)\Vert \le \epsilon$. Taking contrapositives gives the pointwise event inclusion $\lbrace\Vert g(Z _ n^\ast) - g(c)\Vert \gt \epsilon\rbrace \subset \lbrace\Vert Z _ n^\ast - c\Vert \gt \delta\rbrace$ on $\Omega \times \Omega^\ast$, whence monotonicity of regular conditional probability $ℙ^\ast$ yields $0 \le ℙ^\ast(\Vert g(Z _ n^\ast) - g(c)\Vert \gt \epsilon) \le ℙ^\ast(\Vert Z _ n^\ast - c\Vert \gt \delta) \xrightarrow{p} 0$ by `Definition 10.1`, proving $g(Z _ n^\ast) \xrightarrow{p^\ast} g(c)$ (more generally, if $Z _ n^\ast \xrightarrow{p^\ast} Z$ for a random vector $Z$ with $ℙ(Z \in C(g)) = 1$, equivalence of $p^\ast$-convergence with unconditional convergence in probability on $(\Omega \times \Omega^\ast, ℙ \otimes ℙ^\ast)$ from `Definition 10.1` plus the continuous mapping theorem for convergence in probability to a random limit (van der Vaart (1998, Theorem 2.3)) immediately yields $g(Z _ n^\ast) \xrightarrow{p^\ast} g(Z){}$). Continuity at $c$ cannot be dropped: for $g(z) = \mathbb{1}\lbrace z \gt 0\rbrace$ at $c = 0$ and $Z _ n^\ast = \bar{Y}^\ast - \mu$ with $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n^\ast \xrightarrow{p^\ast} 0$ while $ℙ^\ast(g(Z _ n^\ast) = 1) = ℙ^\ast(\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \gt -\sqrt{n}\bar{Y}) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} g(0) = 0$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 562-562; manuscript p. 272.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L727-L744)

---

### Definition 10.2

**Depends on:** Definition (10.10 bootstrap probability and expectation)

**Statement.**
**Definition 10.2** Let $Z _ {n}^{\ast}$ be a sequence of random vectors with conditional distributions $G _ {n}^{\ast}(x)=ℙ^{\ast}\left[Z _ {n}^{\ast} \leq x\right]$. We say that $Z _ {n}^{\ast}$ **converges in bootstrap distribution** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n}^{\ast} \xrightarrow[d^{\ast}]{ } Z$, if for all $x$ at which $G(x)=ℙ[Z \leq x]$ is continuous, $G _ {n}^{\ast}(x) \xrightarrow[p]{ } G(x)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Let $\mu _ n^\ast(\omega) = ℒ^\ast(Z _ n^\ast)(\omega)$ denote the regular conditional law of $Z _ n^\ast \in ℝ^m$ given $\sigma(𝒳 _ n)$ and $\mu = ℒ(Z)$ the deterministic law of $Z$ with CDF $G$. Three foundational properties link `Definition 10.2` to `Mathlib` weak convergence (van der Vaart (1998, Section 23.1); Kosorok (2008, Section 2.2.3)): (i) **Subsequence characterization:** since $C(G)$ contains a countable dense product grid $D _ 1 \times \dots \times D _ m \subset ℝ^m$ determining weak convergence of Borel measures on $ℝ^m$, Riesz diagonalization shows $Z _ n^\ast \xrightarrow{d^\ast} Z$ iff every subsequence $\lbrace n'\rbrace$ admits a further subsequence $\lbrace n''\rbrace$ such that $\mu _ {n''}^\ast(\omega) \Rightarrow \mu$ weakly on $(ℝ^m, ℬ(ℝ^m))$ for $ℙ$-a.e. $\omega \in \Omega$, iff $d _ {\mathrm{BL}}(\mu _ n^\ast, \mu) = \sup _ {\Vert f\Vert _ {\mathrm{BL}} \le 1} \vert 𝔼^\ast[f(Z _ n^\ast)] - 𝔼[f(Z)]\vert \xrightarrow{p} 0$ in the bounded-Lipschitz metric; (ii) **Bootstrap Pólya theorem:** if $G$ is continuous on $ℝ^m$ (e.g. $Z \sim \mathrm{N}(0, \Sigma)$ with ${\Sigma \gt 0}$, or scalar continuous $G$), applying Pólya's theorem samplewise along a.s.-convergent subsequences yields uniform Kolmogorov consistency $\sup _ {x \in ℝ^m} \vert G _ n^\ast(x) - G(x)\vert \xrightarrow{p} 0$; and (iii) **Bootstrap Slutsky lemma:** if $Z _ n^\ast \xrightarrow{d^\ast} Z$, $A _ n^\ast \xrightarrow{p^\ast} A$, and $b _ n^\ast \xrightarrow{p^\ast} b$ for deterministic $A \in ℝ^{k \times m}$ and $b \in ℝ^k$, then along every subsequence there is a further subsequence where $\mu _ {n''}^\ast(\omega) \Rightarrow \mu$ and $ℙ^\ast(\Vert A _ {n''}^\ast - A\Vert + \Vert b _ {n''}^\ast - b\Vert \gt \epsilon)(\omega) \to 0$ for $ℙ$-a.e. $\omega$, so classical Slutsky on $(\Omega^\ast, ℙ^\ast(\cdot \mid \omega))$ gives $ℒ^\ast(A _ {n''}^\ast Z _ {n''}^\ast + b _ {n''}^\ast)(\omega) \Rightarrow ℒ(AZ + b)$ a.s. and hence $A _ n^\ast Z _ n^\ast + b _ n^\ast \xrightarrow{d^\ast} AZ + b$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 568-568; manuscript p. 272.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 10.4

**Depends on:** Definition 10.2, Result (10.10 conditional moments of a bootstrap draw), Definition (10.11 bootstrap sample mean), Theorem 10.20, Theorem 6.4

**Regime.** i.i.d. observations, finite second moment and positive definite covariance.

**Delivers.** Conditional normal limit of the centered and scaled bootstrap mean.

**Statement.**
**Theorem 10.4 Bootstrap CLT.** If $Y _ {i}$ are i.i.d., $𝔼\Vert Y\Vert^{2}\lt\infty$, and $\Sigma=\mathop{\mathrm{var}}\nolimits[Y]\gt0$, then as $n \rightarrow \infty, \sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \xrightarrow[d^{\ast}]{ } \mathrm{N}(0, \Sigma)$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

**Proof.**
We verify conditions for the multivariate Lindeberg CLT (Theorem 6.4). (We cannot use the Lindeberg-Lévy CLT because the conditional distribution depends on $n$.) Conditional on $F _ {n}$, the bootstrap draws $Y _ {i}^{\ast}-\bar{Y}$ are i.i.d. with mean 0 and covariance matrix $\widehat{\Sigma}$. Set $\nu _ {n}^{2}=\lambda _ {\text {min }}(\widehat{\Sigma})$. Note that by the WLLN, $\nu _ {n}^{2} \xrightarrow[p]{ } \nu^{2}=\lambda _ {\text {min }}(\Sigma)\gt0$. Thus for $n$ sufficiently large, $\nu _ {n}^{2}\gt0$ with high probability. Fix ${\epsilon\gt0}$. Equation (6.2) equals

$$
    \begin{aligned}
    \frac{1}{n \nu _ {n}^{2}} \sum _ {i=1}^{n} 𝔼^{\ast}\left[\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \geq \epsilon n \nu _ {n}^{2}\right\rbrace\right] & =\frac{1}{\nu _ {n}^{2}} 𝔼^{\ast}\left[\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \geq \epsilon n \nu _ {n}^{2}\right\rbrace\right] \cr
    & \leq \frac{1}{\epsilon n \nu _ {n}^{4}} 𝔼^{\ast}\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{4} \cr
    & \leq \frac{2^{4}}{\epsilon n \nu _ {n}^{4}} 𝔼^{\ast}\left\Vert Y _ {i}^{\ast}\right\Vert^{4} \cr
    & =\frac{2^{4}}{\epsilon n^{2} \nu _ {n}^{4}} \sum _ {i=1}^{n}\left\Vert Y _ {i}\right\Vert^{4} \cr
    & \xrightarrow[p]{ } 0 .
    \end{aligned}
$$

The second inequality uses Minkowski's inequality (B.34), Liapunov's inequality (B.35), and the $c _ {r}$ inequality (B.6). The following equality is $𝔼^{\ast}\left\Vert Y _ {i}^{\ast}\right\Vert^{4}=n^{-1} \sum _ {i=1}^{n}\left\Vert Y _ {i}\right\Vert^{4}$, which is similar to (10.10). The final convergence holds by the Marcinkiewicz WLLN (Theorem 10.20) with $r=2$ and $u _ {i}=\left\Vert Y _ {i}\right\Vert^{2}$. The conditions for Theorem 6.4 hold and we conclude

$$
    \widehat{\Sigma}^{-1 / 2} \sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑰) .
$$

Since $\widehat{\Sigma} \underset{p^{\ast}}{\longrightarrow} \Sigma$ we deduce that $\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)$ as claimed.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.4`): three points complete the printed proof for Lean 4 (Bickel and Freedman (1981, Theorem 2.1); Singh (1981, Theorem 1.1); van der Vaart (1998, Theorem 23.4)): (1) **Passing from $\xrightarrow{p}$ in the Lindeberg display of the printed proof (condition (6.2)) and singular ${\Sigma \ge 0}$:** The printed proof assumes ${\Sigma \gt 0}$ so $\widehat{\Sigma}^{-1/2}$ exists w.p.a. ${1}$, and shows the conditional Lindeberg integral $L _ n^\ast(\epsilon) = 𝔼^\ast[\Vert\xi _ {ni}^\ast\Vert^2 \mathbb{1}\lbrace\Vert\xi _ {ni}^\ast\Vert \gt \epsilon\rbrace] \xrightarrow{p} 0$ for each fixed ${\epsilon \gt 0}$; to apply the deterministic-sequence `Theorem 6.4`, take any subsequence $\lbrace n'\rbrace$, diagonalize over rational $\epsilon \in ℚ _ {\gt0}$ and $\widehat{\Sigma} _ {n'} \xrightarrow{p} \Sigma$ to extract $\lbrace n''\rbrace$ along which $\widehat{\Sigma} _ {n''}(\omega) \to \Sigma$ and $L _ {n''}^\ast(\epsilon)(\omega) \to 0$ (${\forall \epsilon \gt 0}$) for $ℙ$-a.e. $\omega$, apply `Theorem 6.4` and Slutsky conditionally at each such $\omega$, and invoke the subsequence characterization of `Definition 10.2`. For general positive semidefinite (possibly singular) ${\Sigma \ge 0}$, fix any $t \in ℝ^m$: if $t'\Sigma t = 0$, then $t'(Y _ i - \mu) = 0$ a.s., so $t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}) = 0$ $\text{a.s.-}ℙ \otimes ℙ^\ast$; if $\sigma _ t^2 = t'\Sigma t \gt 0$, the scalar proof gives $t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \xrightarrow{d^\ast} \mathrm{N}(0, \sigma _ t^2)$, whence Lévy's continuity theorem along a.s.-subsequences yields $𝔼^\ast[\exp(i t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}))] \xrightarrow{p} \exp(-\frac{1}{2}t'\Sigma t)$ for all $t \in ℝ^m$ and hence $\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \xrightarrow{d^\ast} \mathrm{N}(0, \Sigma)$. (2) **Necessity of centering at $\bar{Y}$:** Centering at the population mean $\mu$ yields $\sqrt{n}(\bar{Y}^\ast - \mu) = \sqrt{n}(\bar{Y}^\ast - \bar{Y}) + \sqrt{n}(\bar{Y} - \mu)$, whose conditional law given $𝒳 _ n$ shifts by the non-vanishing random offset $Z _ n = \sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} Z \sim \mathrm{N}(0, \Sigma)$ and thus converges in distribution (as a random measure) to the *random* law $\mathrm{N}(Z, \Sigma)$ rather than $\mathrm{N}(0, \Sigma)$. (3) **Sharpness and classic bootstrap failures:** Dropping $𝔼[\Vert Y _ i\Vert^2] \lt \infty$ (e.g. heavy-tailed $Y _ i$ in the $\alpha$-stable domain ${0 \lt \alpha \lt 2}$, Athreya (1987, Theorem 1)) destroys bootstrap consistency; likewise, even with bounded i.i.d. data, the $n\text{-out-of-}n$ bootstrap fails for non-Hadamard-differentiable or boundary problems such as $\theta = \max(\mu, 0)$ at $\mu = 0$ (Andrews (2000, Section 2), where $\sqrt{n}(\max(\bar{Y}^\ast, 0) - \max(\bar{Y}, 0)) \mid 𝒳 _ n \Rightarrow \max(Z + Z^\ast, 0) - \max(Z, 0) \neq \max(Z^\ast, 0){}$) and the sample maximum $\widehat{\theta} = Y _ {(n)}$ on $\mathop{\mathrm{Uniform}}\nolimits[0, \theta]$ (Bickel and Freedman (1981, Counterexample 2), where $ℙ^\ast(n(Y _ {(n)} - Y _ {(n)}^\ast)/Y _ {(n)} = 0) = 1 - (1 - 1/n)^n \to 1 - e^{-1} \approx 0.632$ vs the continuous $\mathop{\mathrm{Exp}}\nolimits(1)$ limit of $n(\theta - Y _ {(n)})/\theta$).

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 574-574; proof lines 1677-1695; manuscript p. 272.

**Note (references).** (1) Andrews, Donald W. K. (2000): “Inconsistency of the bootstrap when a parameter is on the boundary of the parameter space,” *Econometrica*, 68, 399-405. · [DOI 10.1111/1468-0262.00114](https://doi.org/10.1111/1468-0262.00114) (2) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (3) Bickel, Peter J. and David A. Freedman (1981): “Some asymptotic theory for the bootstrap,” *The Annals of Statistics*, 9, 1196-1217. · [DOI 10.1214/aos/1176345637](https://doi.org/10.1214/aos/1176345637) (4) Singh, Kesar (1981): “On the asymptotic accuracy of Efron’s bootstrap,” *The Annals of Statistics*, 9, 1187-1195. · [DOI 10.1214/aos/1176345636](https://doi.org/10.1214/aos/1176345636) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L597-L695)

---

### Theorem 10.5

**Depends on:** Definition 10.2

**Regime.** Bootstrap weak convergence and a discontinuity set with zero probability under the stated condition.

**Delivers.** Bootstrap weak convergence of the transformed sequence.

**Statement.**
**Theorem 10.5 Bootstrap Continuous Mapping Theorem**
If $Z _ {n}^{\ast} \xrightarrow[d^{\ast}]{ } Z$ as $n \rightarrow \infty$ and $g: ℝ^{m} \rightarrow ℝ^{k}$ has the set of discontinuity points $D _ {g}$ such that $ℙ^{\ast}\left[Z^{\ast} \in D _ {g}\right]=0$, then $g\left(Z _ {n}^{\ast}\right) \xrightarrow[d^{\ast}]{ } g(Z)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (printed slip).** The condition on the set of discontinuity points is printed as $ℙ^{\ast}\left[Z^{\ast} \in D _ {g}\right]=0$, with the bootstrap probability and a $Z^{\ast}$ that is not defined. As in the ordinary continuous mapping theorem, the condition concerns the limit $Z$: read $ℙ\left[Z \in D _ {g}\right]=0$.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.5`): Read the continuity condition with the true limit $Z \in ℝ^m$, namely $ℙ(Z \in D _ g) = 0$ for the Borel set $D _ g \subset ℝ^m$ of discontinuity points of $g : ℝ^m \to ℝ^k$ (noting the printed slip $ℙ^\ast[Z^\ast \in D _ g] = 0$). Fix any continuity point $y \in C(G _ g)$ of the CDF $G _ g$ of $g(Z)$, and let $\lbrace n'\rbrace$ be an arbitrary subsequence of $ℕ$. By the subsequence characterization of `Definition 10.2`, there exists a further subsequence $\lbrace n''\rbrace$ and an event $\Omega _ 0 \in ℱ$ with $ℙ(\Omega _ 0) = 1$ such that for every $\omega \in \Omega _ 0$, the regular conditional law $\mu _ {n''}^\ast(\omega) = ℒ^\ast(Z _ {n''}^\ast)(\omega)$ converges weakly to $\mu = ℒ(Z)$ on $(ℝ^m, ℬ(ℝ^m))$. For each fixed $\omega \in \Omega _ 0$, since $\mu(D _ g) = ℙ(Z \in D _ g) = 0$, the ordinary Continuous Mapping Theorem (`Theorem 6.7`) applied to the deterministic sequence of probability measures $\lbrace\mu _ {n''}^\ast(\omega)\rbrace$ gives $\mu _ {n''}^\ast(\omega) \circ g^{-1} \Rightarrow \mu \circ g^{-1}$, and since $y \in C(G _ g)$, $ℙ^\ast(g(Z _ {n''}^\ast) \le y)(\omega) \to ℙ(g(Z) \le y)$. Because every subsequence $\lbrace n'\rbrace$ has a further subsequence $\lbrace n''\rbrace$ along which $ℙ^\ast(g(Z _ {n''}^\ast) \le y) \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} ℙ(g(Z) \le y)$, Riesz's subsequence criterion implies $ℙ^\ast(g(Z _ n^\ast) \le y) \xrightarrow{p} ℙ(g(Z) \le y)$ along the full sequence, i.e. $g(Z _ n^\ast) \xrightarrow{d^\ast} g(Z)$. Dropping $ℙ(Z \in D _ g) = 0$ falsifies the claim: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n^\ast = \bar{Y}^\ast - \mu \xrightarrow{d^\ast} 0 = Z$, and $g(z) = \mathbb{1}\lbrace z \gt 0\rbrace$ ($D _ g = \lbrace0\rbrace$), then $ℙ^\ast(g(Z _ n^\ast) \le 1/2) = ℙ^\ast(\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \le -\sqrt{n}\bar{Y}) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 1 = ℙ(g(0) \le 1/2)$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 580-581; manuscript p. 273.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L1157-L1212)

---

### Theorem 10.6

**Depends on:** Definition 10.2, Exercise 10.7

**Regime.** Consistent original estimate, conditional weak limit for the centered bootstrap estimate, continuously differentiable map near the target.

**Delivers.** Conditional delta-method limit and its covariance in the normal case.

**Statement.**
**Theorem 10.6 Bootstrap Delta Method:**
If $\widehat{\mu} \underset{p}{\longrightarrow} \mu, \sqrt{n}\left(\widehat{\mu}^{\ast}-\widehat{\mu}\right) \underset{d^{\ast}}{\longrightarrow} \xi$, and $g(u)$ is continuously differentiable in a neighborhood of $\mu$, then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(g\left(\widehat{\mu}^{\ast}\right)-g(\widehat{\mu})\right) \underset{d^{\ast}}{\longrightarrow} 𝑮^{\prime} \xi
$$

where $𝑮(x)=\frac{\partial}{\partial x} g(x)^{\prime}$ and $𝑮=𝑮(\mu)$. In particular, if $\xi \sim \mathrm{N}(0, 𝑽)$ then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(g\left(\widehat{\mu}^{\ast}\right)-g(\widehat{\mu})\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮^{\prime} 𝑽 𝑮\right) .
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.7."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.6`): Assume $a _ n \to \infty$ ($a _ n \gt 0$), $\widehat{\theta} _ n \xrightarrow{p} \theta \in ℝ^m$, $a _ n(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n) \xrightarrow{d^\ast} \xi \sim \mathrm{N}(0, \Sigma)$ (${\Sigma \ge 0}$), and $g : U \to ℝ^k$ is continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\theta$ with Jacobian $𝑮(u) = \frac{\partial}{\partial u} g(u)' \in ℝ^{m \times k}$ and $𝑮 = 𝑮(\theta)$ (defining $g(\widehat{\theta} _ n^\ast)$ measurably outside $U$). Choose ${\delta \gt 0}$ so the closed ball $\overline{B}(\theta, 2\delta) \subset U$. Because $a _ n \to \infty$ and $Z _ n^\ast = a _ n(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n) \xrightarrow{d^\ast} \xi$, Bootstrap Slutsky (`Definition 10.2`) gives $\widehat{\theta} _ n^\ast - \widehat{\theta} _ n = a _ n^{-1} Z _ n^\ast \xrightarrow{p^\ast} 0$, while $\widehat{\theta} _ n \xrightarrow{p} \theta$ gives $\widehat{\theta} _ n \xrightarrow{p^\ast} \theta$ by `Theorem 10.1`; hence $\widehat{\theta} _ n^\ast \xrightarrow{p^\ast} \theta$ and the indicator $I _ n^\ast = \mathbb{1}\lbrace\widehat{\theta} _ n \in B(\theta, \delta),\thinspace \widehat{\theta} _ n^\ast \in B(\theta, 2\delta)\rbrace \xrightarrow{p^\ast} 1$. On $\lbrace I _ n^\ast = 1\rbrace$, the line segment between $\widehat{\theta} _ n$ and $\widehat{\theta} _ n^\ast$ lies inside $\overline{B}(\theta, 2\delta) \subset U$, so the Fundamental Theorem of Calculus along $t \mapsto g(\widehat{\theta} _ n + t(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n))$ yields $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) = \widetilde{𝑮} _ n^{\ast\prime} Z _ n^\ast$ where $\widetilde{𝑮} _ n^\ast = \int _ 0^1 𝑮(\widehat{\theta} _ n + t(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n))\thinspace dt$ on $\lbrace I _ n^\ast = 1\rbrace$ (and $\widetilde{𝑮} _ n^\ast = 𝑮$ on $\lbrace I _ n^\ast = 0\rbrace$). For any ${\epsilon \gt 0}$, continuity of $𝑮(\cdot)$ at $\theta$ gives $\eta \in (0, 2\delta)$ such that $\Vert u - \theta\Vert \le \eta \implies \Vert 𝑮(u) - 𝑮\Vert \le \epsilon$, whence $\lbrace\Vert\widetilde{𝑮} _ n^\ast - 𝑮\Vert \gt \epsilon\rbrace \subset \lbrace I _ n^\ast = 0\rbrace \cup \lbrace\Vert\widehat{\theta} _ n - \theta\Vert \gt \eta\rbrace \cup \lbrace\Vert\widehat{\theta} _ n^\ast - \theta\Vert \gt \eta\rbrace$, proving $\widetilde{𝑮} _ n^\ast \xrightarrow{p^\ast} 𝑮$; also $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) - \widetilde{𝑮} _ n^{\ast\prime} Z _ n^\ast$ vanishes on $\lbrace I _ n^\ast = 1\rbrace$ and hence is $o _ {p^\ast}(1)$. By Bootstrap Slutsky (`Definition 10.2`) and `Theorem 10.5`, $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) = 𝑮' Z _ n^\ast + (\widetilde{𝑮} _ n^\ast - 𝑮)' Z _ n^\ast + o _ {p^\ast}(1) \xrightarrow{d^\ast} 𝑮'\xi \sim \mathrm{N}(0, 𝑮'\Sigma 𝑮)$ (van der Vaart (1998, Theorem 23.5)). Note that if $𝑮 = 0$ and $\nabla^2 g(\theta) = 𝑯 \neq 0$, the first-order limit degenerates to ${0}$, while at the second-order rate $a _ n^2 = n$ the bootstrap *fails*: $n(g(\bar{Y}^\ast) - g(\bar{Y})) = \sqrt{n}\nabla g(\bar{Y})'[\sqrt{n}(\bar{Y}^\ast - \bar{Y})] + \frac{1}{2}[\sqrt{n}(\bar{Y}^\ast - \bar{Y})]'𝑯[\sqrt{n}(\bar{Y}^\ast - \bar{Y})] + o _ {p^\ast}(1) \Rightarrow (𝑯Z)'Z^\ast + \frac{1}{2}Z^{\ast\prime}𝑯Z^\ast \neq \frac{1}{2}Z^{\ast\prime}𝑯Z^\ast$ (Babu (1984)).

**Note.** The book defers the proof to Exercise 10.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 583-594; manuscript p. 273.

**Note (references).** (1) Babu, Gutti Jogesh (1984): “Bootstrapping statistics with linear combinations of chi-squares as weak limit,” *Sankhyā, Series A*, 46, 85-93. · No DOI, ISBN or JSTOR identifier found. (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L266-L378)

---

### Theorem 10.7

**Depends on:** Definition 10.2, Theorem 10.4, Theorem 10.6, Exercise 10.8, Theorem 6.10

**Regime.** i.i.d. observations, square-integrable transformed observations, continuous derivative near their mean; inherited: Theorem 6.10.

**Delivers.** Conditional asymptotic normality of a smooth function of sample averages.

**Statement.**
**Theorem 10.7** Under the assumptions of Theorem 6.10, that is, if $Y _ {i}$ is i.i.d., $\mu=𝔼[h(Y)], \theta=g(\mu), 𝔼\Vert h(Y)\Vert^{2}\lt\infty$, and $𝑮(x)=\frac{\partial}{\partial x} g(x)^{\prime}$ is continuous in a neighborhood of $\mu$, for $\widehat{\theta}=g(\widehat{\mu})$ with $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right)$ and $\widehat{\theta}^{\ast}=g\left(\widehat{\mu}^{\ast}\right)$ with $\widehat{\mu}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}^{\ast}\right)$, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=𝑮^{\prime} 𝑽 𝑮, 𝑽=𝔼\left[(h(Y)-\mu)(h(Y)-\mu)^{\prime}\right]$ and $𝑮=𝑮(\mu)$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.8."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.7`): Assume $Y _ 1, \dots, Y _ n$ are i.i.d., $h : 𝒴 \to ℝ^m$ is Borel measurable with $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ (equivalent to existence and finiteness of $\Sigma = \mathop{\mathrm{var}}\nolimits[h(Y _ 1)] \in ℝ^{m \times m}$), $\mu = 𝔼[h(Y _ 1)]$, and $g : U \to ℝ^k$ is continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\mu$ with $𝑮 = \frac{\partial}{\partial x} g(\mu)' \in ℝ^{m \times k}$. Set $W _ i = h(Y _ i)$ ($i = 1, \dots, n$); then $W _ 1, \dots, W _ n$ are i.i.d. in $L^2(ℙ)$ with $𝔼[W _ i] = \mu$ and $\mathop{\mathrm{var}}\nolimits(W _ i) = \Sigma$, and under nonparametric resampling $W _ i^\ast = h(Y _ i^\ast) = W _ {I _ i^\ast}$ is an exact bootstrap resample from $(W _ 1, \dots, W _ n)$ with $\widehat{\mu} = \bar{W}$ and $\widehat{\mu}^\ast = \bar{W}^\ast$. By `Theorem 6.1`, $\widehat{\mu} \xrightarrow{p} \mu$; by `Theorem 10.4` applied to $(W _ 1, \dots, W _ n)$, $\sqrt{n}(\widehat{\mu}^\ast - \widehat{\mu}) \xrightarrow{d^\ast} \mathrm{N}(0, \Sigma)$. Applying `Theorem 10.6` with $a _ n = \sqrt{n}$, $\widehat{\theta} _ n = \widehat{\mu}$, $\widehat{\theta} _ n^\ast = \widehat{\mu}^\ast$, and smooth map $g$ immediately yields $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) = \sqrt{n}(g(\widehat{\mu}^\ast) - g(\widehat{\mu})) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \theta)$ where $𝑽 _ \theta = 𝑮'\Sigma 𝑮$ (allowing $𝑽 _ \theta \ge 0$ possibly singular under $\mathrm{N}(0, 0) = \delta _ 0$).

**Note.** The book defers the proof to Exercise 10.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 600-606; manuscript p. 273.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L746-L777)

---

### Definition (10.12 bootstrap plug-in covariance)

**Depends on:** Definition (10.11 bootstrap sample mean)

**Statement.**
For some bootstrap applications we use bootstrap estimates of variance. The plug-in estimator of $𝑽 _ {\theta}$ is $\widehat{𝑽} _ {\theta}=\widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}$ where $\widehat{𝑮}=𝑮(\widehat{\mu})$ and

$$
    \widehat{𝑽}=\frac{1}{n} \sum _ {i=1}^{n}\left(h\left(Y _ {i}\right)-\widehat{\mu}\right)\left(h\left(Y _ {i}\right)-\widehat{\mu}\right)^{\prime} .
$$

The bootstrap version is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\ast} & =\widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast} \cr
    \widehat{𝑮}^{\ast} & =𝑮\left(\widehat{\mu}^{\ast}\right) \cr
    \widehat{𝑽}^{\ast} & =\frac{1}{n} \sum _ {i=1}^{n}\left(h\left(Y _ {i}^{\ast}\right)-\widehat{\mu}^{\ast}\right)\left(h\left(Y _ {i}^{\ast}\right)-\widehat{\mu}^{\ast}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ \theta^\ast$ requires $\widehat{\mu}^\ast \in U$, the domain on which $𝑮(x) = \frac{\partial}{\partial x} g(x)'$ is defined; on the finite-sample event $\lbrace\widehat{\mu}^\ast \notin U\rbrace$ (whose conditional probability $ℙ^\ast(\widehat{\mu}^\ast \notin U) \xrightarrow{p} 0$ whenever $\mu \in U^\circ$ and $𝔼[\Vert h(Y _ 1)\Vert] \lt \infty$ by `Theorem 10.2`), one sets $𝑮^\ast = 0$ (or $\widehat{𝑮}$) so $\widehat{𝑽} _ \theta^\ast = 𝑮^{\ast\prime}\widehat{\Sigma}^\ast 𝑮^\ast$ is globally Borel measurable and symmetric positive semidefinite for every bootstrap realization.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 612-626; manuscript p. 273-274.

---

### Theorem 10.8

**Depends on:** Theorem 10.7, Definition (10.12 bootstrap plug-in covariance), Theorem 10.2, Theorem 10.3, Exercise 10.9

**Regime.** i.i.d. smooth-function model; inherited: Theorem 10.7.

**Delivers.** Bootstrap consistency of the plug-in covariance estimator.

**Statement.**
**Theorem 10.8** Under the assumptions of Theorem 10.7, $\widehat{𝑽} _ {\theta}^{\ast} \xrightarrow[p^{\ast}]{ } 𝑽 _ {\theta}$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.9."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.8`): Assume $Y _ 1, \dots, Y _ n$ are i.i.d. with $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $\mu = 𝔼[h(Y _ 1)]$, $\Sigma = \mathop{\mathrm{var}}\nolimits[h(Y _ 1)] = 𝔼[h(Y _ 1)h(Y _ 1)'] - \mu\mu'$, and $g : U \to ℝ^k$ is $C^1$ on an open neighborhood $U \ni \mu$ so $x \mapsto 𝑮(x) = \frac{\partial}{\partial x} g(x)'$ is continuous at $\mu$. Set $W _ i = h(Y _ i) \in ℝ^m$ and $S _ i = \mathop{\mathrm{vec}}\nolimits(W _ i W _ i') \in ℝ^{m^2}$; since $𝔼[\Vert W _ i\Vert] \le (1 + 𝔼[\Vert W _ i\Vert^2])/2 \lt \infty$ and $𝔼[\Vert S _ i\Vert] = 𝔼[\Vert W _ i\Vert^2] \lt \infty$, both $\lbrace W _ i\rbrace$ and $\lbrace S _ i\rbrace$ are i.i.d. in $L^1(ℙ)$ and hence uniformly integrable. Applying `Theorem 10.2` (Bootstrap WLLN) gives $\widehat{\mu}^\ast = \frac{1}{n}\sum _ {i=1}^n W _ i^\ast \xrightarrow{p^\ast} \mu$ and $\frac{1}{n}\sum _ {i=1}^n W _ i^\ast W _ i^{\ast\prime} \xrightarrow{p^\ast} 𝔼[W _ 1 W _ 1']$. By `Theorem 10.3` (Bootstrap CMT in probability) applied first to the polynomial map $(A, v) \mapsto A - v v'$ and to $x \mapsto 𝑮(x)$ (continuous at $\mu$), we obtain $\widehat{\Sigma}^\ast = \widehat{𝑽}^\ast = \frac{1}{n}\sum _ {i=1}^n W _ i^\ast W _ i^{\ast\prime} - \widehat{\mu}^\ast\widehat{\mu}^{\ast\prime} \xrightarrow{p^\ast} 𝔼[W _ 1 W _ 1'] - \mu\mu' = \Sigma$ and $𝑮^\ast = 𝑮(\widehat{\mu}^\ast) \xrightarrow{p^\ast} 𝑮(\mu) = 𝑮$; a final application of `Theorem 10.3` to the continuous matrix multiplication $(B, C) \mapsto B' C B$ proves $\widehat{𝑽} _ \theta^\ast = 𝑮^{\ast\prime}\widehat{\Sigma}^\ast 𝑮^\ast \xrightarrow{p^\ast} 𝑮'\Sigma 𝑮 = 𝑽 _ \theta$.

**Note.** The book defers the proof to Exercise 10.9, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 630-630; manuscript p. 274.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L2006-L2119)

---

### Definition (10.13 normalized bootstrap variance estimator)

**Depends on:** Definition (10.7 bootstrap estimator of variance), Definition 10.2

**Statement.**
To do so it is useful to focus on a normalized version of the estimator so that the asymptotic variance is not degenerate. Suppose that for some sequence $a _ {n}$ we have

$$
    Z _ {n}=a _ {n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \xi \qquad (10.15)
$$

and

$$
    Z _ {n}^{\ast}=a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.16)
$$

for some limit distribution $\xi$. That is, for some normalization, both $\widehat{\theta}$ and $\widehat{\theta}^{\ast}$ have the same asymptotic distribution. This is quite general as it includes the smooth function model. The conventional bootstrap estimator of the variance of $Z _ {n}$ is the sample variance of the bootstrap draws $\left\lbrace Z _ {n}^{\ast}(b): b=1, \ldots, B\right\rbrace$. This equals the estimator (10.7) multiplied by $a _ {n}^{2}$. Thus it is equivalent (up to scale) whether we discuss estimating the variance of $\widehat{\theta}$ or $Z _ {n}$.

The bootstrap estimator of variance of $Z _ {n}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\mathrm{boot}, \mathrm{\nobreakspace B}} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z _ {n}^{\ast}(b)-Z _ {n}^{\ast}\right)\left(Z _ {n}^{\ast}(b)-Z _ {n}^{\ast}\right)^{\prime} \cr
    \bar{Z} _ {n}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast}(b) .
    \end{aligned}
$$

Notice that we index the estimator by the number of bootstrap replications $B$.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)^{\prime}  \qquad (10.7)\cr
    \bar{\theta}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta}^{\ast}(b) .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the bootstrap estimator of variance of $Z _ {n}$, the term subtracted in both factors is printed $Z _ {n}^{\ast}$, without a bar. It is the average of the $B$ draws defined in the second line: read $\bar{Z} _ {n}^{\ast}$.

**Note (addendum).** Mathematical completion: Because $a _ n \gt 0$ is deterministic and $\widehat{\theta}$ is fixed conditional on $𝒳 _ n$, centering cancels $\widehat{\theta}$: $Z _ n^\ast(b) - \bar{Z} _ n^\ast = a _ n(\widehat{\theta} _ b^\ast - \bar{\theta}^\ast)$ where $\bar{\theta}^\ast = \frac{1}{B}\sum _ {b=1}^B \widehat{\theta} _ b^\ast$, so $\widehat{𝑽} _ \theta^{\mathrm{boot},B} = a _ n^2 \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}}$ identically for every $B \ge 2$; its ideal infinite-replication counterpart is the $\sigma(𝒳 _ n)$-measurable conditional covariance matrix $\widehat{𝑽} _ \theta^{\mathrm{boot}} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] = 𝔼^\ast[(Z _ n^\ast - 𝔼^\ast[Z _ n^\ast])(Z _ n^\ast - 𝔼^\ast[Z _ n^\ast])']$, which is finite $ℙ$-a.s. iff $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ $ℙ$-a.s.

**Note.** Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 638-661; manuscript p. 274.

---

### Theorem 10.9

**Depends on:** Definition (10.13 normalized bootstrap variance estimator), Definition 10.2, Definition 10.1

**Regime.** Normalized sample and bootstrap roots have the same weak limit, squared bootstrap roots uniformly integrable.

**Delivers.** Replication variance converges to the conditional variance, which converges to the limiting variance.

**Statement.**
**Theorem 10.9** If (10.15) and (10.16) hold for some sequence $a _ {n}$ and $\left\Vert Z _ {n}^{\ast}\right\Vert^{2}$ is uniformly integrable, then as $B \rightarrow \infty$

$$
    \widehat{𝑽} _ {\theta}^{\text {boot,B }} \underset{p^{\ast}}{\longrightarrow} \widehat{𝑽} _ {\theta}^{\text {boot }}=\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast}\right],
$$

and as $n \rightarrow \infty$

$$
    \widehat{𝑽} _ {\theta}^{\text {boot }} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[\xi] .
$$

**Referenced equations:**

$$
    Z _ {n}=a _ {n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \xi \qquad (10.15)
$$

$$
    Z _ {n}^{\ast}=a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.16)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.9`): Read $\mathop{\mathrm{var}}\nolimits[Z _ n^\ast]$ in the first display as the conditional bootstrap variance $\widehat{𝑽} _ \theta^{\mathrm{boot}} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast]$. Importantly, in downstream applications (`Result (10.13 variance consistency for the mean)`, `Theorem 10.10`, `Theorem 10.12`), one proves $𝔼^\ast[\Vert Z _ n^\ast\Vert^4] = O _ p(1)$ rather than $\sup _ n 𝔼[\Vert Z _ n^\ast\Vert^4] \lt \infty$ (indeed in `Theorem 10.10` with $g(x) = x^2$, $𝔼[\Vert Z _ n^\ast\Vert^2] = \infty$ whenever $𝔼[\vert h(Y)\vert^4] = \infty$); thus the sharp Lean-4 hypothesis for `Theorem 10.9` is **conditional uniform integrability in probability** of $\Vert Z _ n^\ast\Vert^2$, namely $\lim _ {M \to \infty} \limsup _ {n \to \infty} ℙ(𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \gt \epsilon) = 0$ for all ${\epsilon \gt 0}$ (together with $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ $ℙ$-a.s. for each $n$), which is strictly implied *both* by unconditional uniform integrability of $\Vert Z _ n^\ast\Vert^2$ (via Markov's inequality $ℙ(𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \gt \epsilon) \le \epsilon^{-1}𝔼[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$) *and* by $𝔼^\ast[\Vert Z _ n^\ast\Vert^{2+\delta}] = O _ p(1)$ for any ${\delta \gt 0}$ (via conditional Markov $𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \le M^{-\delta/2}𝔼^\ast[\Vert Z _ n^\ast\Vert^{2+\delta}]$). *(1) Limit as* $B \to \infty$ *at fixed* $n$: For every $\omega$ in the $\text{probability-}{1}$ event $\lbrace 𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty\rbrace$, $\lbrace Z _ n^\ast(b)\rbrace _ {b=1}^B$ are i.i.d. under $ℙ^\ast(\cdot \mid \omega)$ in $L^2(ℙ^\ast(\cdot \mid \omega))$, so Kolmogorov's WLLN (`Theorem 6.1`) and CMT (`Theorem 6.6`) on $(\Omega^\ast, ℙ^\ast(\cdot \mid \omega))$ give $\bar{Z} _ n^\ast = \frac{1}{B}\sum _ {b=1}^B Z _ n^\ast(b) \overset{ℙ^\ast(\cdot \mid \omega)\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 𝔼^\ast[Z _ n^\ast]$ and $\frac{1}{B}\sum _ {b=1}^B Z _ n^\ast(b)Z _ n^\ast(b)' \overset{ℙ^\ast(\cdot \mid \omega)\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}]$, whence $ℙ^\ast(\Vert\widehat{𝑽} _ \theta^{\mathrm{boot},B} - \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast]\Vert \gt \epsilon)(\omega) \to 0$ $\text{a.s.-}ℙ$ and hence in probability as $B \to \infty$. *(2) Limit as* $n \to \infty$: Define the bounded continuous maps $\psi _ M(z) = (z z') \min(1, M / \Vert z\Vert^2)$ (with $\psi _ M(0) = 0$) and $\phi _ M(z) = z \min(1, M^{1/2}/\Vert z\Vert)$ for $M \gt 0$. By (10.16) and the subsequence characterization (`Definition 10.2`), along every subsequence $\lbrace n'\rbrace$ there is $\lbrace n''\rbrace$ along which $ℒ^\ast(Z _ {n''}^\ast)(\omega) \Rightarrow ℒ(\xi)$ $\text{a.s.-}ℙ$, so bounded continuous convergence gives $𝔼^\ast[\psi _ M(Z _ n^\ast)] \xrightarrow{p} 𝔼[\psi _ M(\xi)]$ and $𝔼^\ast[\phi _ M(Z _ n^\ast)] \xrightarrow{p} 𝔼[\phi _ M(\xi)]$ as $n \to \infty$ for each $M \gt 0$. Conditional UI in probability implies $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] = O _ p(1)$, so monotone convergence on $\mathop{\mathrm{tr}}\nolimits 𝔼[\psi _ M(\xi)] \le \mathop{\mathrm{plim}}\nolimits\inf 𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ ensures $𝔼[\Vert\xi\Vert^2] \lt \infty$, hence $𝔼[\psi _ M(\xi)] \to 𝔼[\xi\xi']$ and $𝔼[\phi _ M(\xi)] \to 𝔼[\xi]$ as $M \to \infty$ by dominated convergence; meanwhile $\Vert 𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}] - 𝔼^\ast[\psi _ M(Z _ n^\ast)]\Vert _ F \le 𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$ and $\Vert 𝔼^\ast[Z _ n^\ast] - 𝔼^\ast[\phi _ M(Z _ n^\ast)]\Vert \le M^{-1/2}𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace]$ both vanish in probability as $M \to \infty$ uniformly in large $n$. Thus a ${3\epsilon}$ argument gives $𝔼^\ast[Z _ n^\ast Z _ n^{\ast\prime}] \xrightarrow{p} 𝔼[\xi\xi']$ and $𝔼^\ast[Z _ n^\ast] \xrightarrow{p} 𝔼[\xi]$, so $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[\xi]$ and hence $\xrightarrow{p^\ast}$ by `Theorem 10.1` (note (10.15) is only used to identify $\mathop{\mathrm{var}}\nolimits[\xi]$ as the asymptotic variance $𝑽 _ \theta$ of $Z _ n$). **Counterexample without UI (Ghosh, Parr, Singh, and Babu (1984, Theorem 1)):** Take $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and $g(x) = x + \exp(e^{x^2}) - e \in C^\infty(ℝ)$; then $g(0) = 0$ and $g'(0) = 1$ so $Z _ n^\ast = \sqrt{n}(g(\bar{Y}^\ast) - g(\bar{Y})) \xrightarrow{d^\ast} \mathrm{N}(0, 1)$ by `Theorem 10.7`, yet $ℙ(\max _ {1 \le i \le n} Y _ i \ge \sqrt{1.5\log n}) \to 1$ and the single atom $\bar{Y}^\ast = \max _ i Y _ i$ has conditional mass $\ge n^{-n} = e^{-n\log n}$ with $g(\max _ i Y _ i)^2 \ge \exp(2 n^{3/2})$, driving $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] \ge \frac{1}{8} n \exp(2 n^{3/2} - n\log n) \xrightarrow{p} +\infty$.

**Note.** Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 665-675; manuscript p. 275.

**Note (references).** (1) Ghosh, Malay, William C. Parr, Kesar Singh, and G. Jogesh Babu (1984): “A note on bootstrapping the sample median,” *The Annals of Statistics*, 12, 1130-1135. · [DOI 10.1214/aos/1176346731](https://doi.org/10.1214/aos/1176346731)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1527-L1547). Also: [`theorem_10_9`](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1385-L1417)

---

### Result (10.13 variance consistency for the mean)

**Depends on:** Theorem 10.9, Result (10.11 moments of the bootstrap mean), Theorem 10.20, Theorem 6.13

**Regime.** i.i.d. scalar observations with finite variance.

**Delivers.** Uniform square integrability of the normalized bootstrap mean and variance consistency.

**Statement.**
Theorem 6.13 shows that this implies that $Z _ {n}^{\ast 2}$ is uniformly integrable. Thus if $Y$ has a finite variance the normalized bootstrap sample mean is uniformly square integrable and the bootstrap estimate of variance is consistent by Theorem 10.9.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼^{\ast}\left[Z _ {n}^{\ast 3}\right] & =\widehat{\kappa} _ {3} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right] & =\widehat{\kappa} _ {4} / n+3 \widehat{\kappa} _ {2}^{2}  \qquad (10.14)\cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 5}\right] & =\widehat{\kappa} _ {5} / n^{3 / 2}+10 \widehat{\kappa} _ {3} \widehat{\kappa} _ {2} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 6}\right] & =\widehat{\kappa} _ {6} / n^{2}+\left(15 \widehat{\kappa} _ {4} \kappa _ {2}+10 \widehat{\kappa} _ {3}^{2}\right) / n+15 \widehat{\kappa} _ {2}^{3}
    \end{aligned}
$$

**Proof.**
This condition is reasonably straightforward to verify for the case of a scalar sample mean with a finite variance. That is, suppose $Z _ {n}^{\ast}=\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right)$ and $𝔼\left[Y^{2}\right]\lt\infty$. In (10.14) we calculated the exact fourth central moment of $Z _ {n}^{\ast}$ :

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]=\frac{\widehat{\kappa} _ {4}}{n}+3 \widehat{\sigma}^{4}=\frac{\widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}}{n}+3 \widehat{\sigma}^{4}
$$

where $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}$ and $\widehat{\mu} _ {4}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{4}$. The assumption $𝔼\left[Y^{2}\right]\lt\infty$ implies that $𝔼\left[\widehat{\sigma}^{2}\right]=O(1)$ so $\widehat{\sigma}^{2}=O _ {p}(1)$. Furthermore, $n^{-1} \widehat{\mu} _ {4}=n^{-2} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{4}=o _ {p}(1)$ by the Marcinkiewicz WLLN (Theorem 10.20). It follows that

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]=n^{2} 𝔼^{\ast}\left[\left(\bar{Y}^{\ast}-\bar{Y}\right)^{4}\right]=O _ {p}(1) . \qquad (10.17)
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.13 variance consistency for the mean)`): Note how the final step connects to `Theorem 10.9`: when $𝔼[Y^2] \lt \infty$ and $𝔼[Y^4] = \infty$, $𝔼[Z _ n^{\ast4}] = \frac{1}{n}𝔼[\widehat{\kappa} _ 4] + 3𝔼[\widehat{\sigma}^4] = +\infty$ unconditionally, so unconditional `Theorem 6.13` ($𝔼\vert W _ n\vert^{1+\delta} \le C \lt \infty$) cannot be applied to $W _ n = Z _ n^{\ast2}$ directly; instead, (10.17) proves $𝔼^\ast[Z _ n^{\ast4}] = O _ p(1)$, which via conditional Markov inequality $𝔼^\ast[Z _ n^{\ast2}\mathbb{1}\lbrace Z _ n^{\ast2} \gt M\rbrace] \le M^{-1}𝔼^\ast[Z _ n^{\ast4}] = M^{-1} O _ p(1)$ immediately establishes conditional uniform integrability in probability of $Z _ n^{\ast2}$ in `Theorem 10.9`! (Alternatively, for the linear sample mean $Z _ n^\ast = \sqrt{n}(\bar{Y}^\ast - \bar{Y}) \in ℝ^m$ with $𝔼[\Vert Y\Vert^2] \lt \infty$, `Result (10.11 moments of the bootstrap mean)` gives $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] = \widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ directly in closed form, which converges in probability to $\Sigma = \mathop{\mathrm{var}}\nolimits(Y)$ by `Theorem 6.1` without needing fourth moments at all; moreover $Z _ n^{\ast2}$ *is* also unconditionally uniformly integrable for the sample mean because splitting $Y _ i = Y _ i^{\le K} + Y _ i^{\gt K}$ at truncation level $K$ bounds $𝔼[\Vert Z _ n^\ast - Z _ {n,K}^\ast\Vert^2] = \frac{n-1}{n}\mathop{\mathrm{tr}}\nolimits\mathop{\mathrm{var}}\nolimits(Y _ 1^{\gt K}) \le 𝔼[\Vert Y _ 1\Vert^2 \mathbb{1}\lbrace\Vert Y _ 1\Vert \gt K\rbrace] \to 0$ uniformly in $n$ while $\sup _ n 𝔼[\Vert Z _ {n,K}^\ast\Vert^4] \le C _ K \lt \infty$).

**Note.** The argument is in the running text on working-copy lines 679–689. Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 691-691; proof lines 679-689; manuscript p. 275.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L2246-L2389)

---

[Previous part](part_02.md) · [Next part](part_04.md)
