[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.5 asymptotic interval for a sample mean)

**Depends on:** Definition (14.3 normal-based interval), Definition 14.5, Theorem 8.3

**Regime.** Sampling from F with finite variance, using the sample mean and its estimated standard error.

**Delivers.** Coverage of the normal-based sample-mean interval converges to the nominal level.

**Statement.**
Let $X \sim F$ with mean $\mu$, variance $\sigma^{2}$ with estimators $\widehat{\mu}=\bar{X} _ {n}$ for $\mu$ and $s^{2}$ for $\sigma^{2}$. The standard error for $\widehat{\mu}$ is $s(\widehat{\mu})=s / n^{1 / 2}$. The interval (14.2) equals

$$
    C=\left[\widehat{\mu}-Z _ {1-\alpha / 2} s / n^{1 / 2}, \quad \widehat{\mu}+Z _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

Thus the interval $C$ is a $1-\alpha$ asymptotic confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

**Proof.**
Using the same steps as in the previous section, the coverage probability is

$$
    \begin{aligned}
    ℙ[\mu \in C] & =ℙ\left[\widehat{\mu}-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu \leq \widehat{\mu}+Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu-\widehat{\mu} \leq Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[Z _ {1-\alpha / 2} s / n^{1 / 2} \geq \widehat{\mu}-\mu \geq-Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \widehat{\mu}-\mu \leq Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[Z _ {\alpha / 2} \leq T \leq Z _ {1-\alpha / 2}\right] \cr
    & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) .
    \end{aligned}
$$

Here, $G _ {n}(x \mid F)$ is the sampling distribution of $T$.

By the central limit theorem, for any $F$ with a finite variance, $G _ {n}(x \mid F) \longrightarrow \Phi(x)$. Thus

$$
    \begin{aligned}
    ℙ[\mu \in C] & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) \cr
    & \rightarrow \Phi\left(Z _ {1-\alpha / 2}\right)-\Phi\left(Z _ {\alpha / 2}\right) \cr
    & =1-\frac{\alpha}{2}-\frac{\alpha}{2}=1-\alpha .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Both the statement and the proof omit essential hypotheses and steps (`hansen_2022_econometrics :: Theorem 7.12` specialized to $k = 1$; van der Vaart (1998, Example 2.10)): (1) *Complete hypotheses*: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. from $F$ with $n \ge 2$, $\alpha \in (0, 1)$, and strictly positive finite variance $0 \lt \sigma^{2} = \mathop{\mathrm{var}}\nolimits _ {F}[X] \lt \infty$. Counterexample when $\sigma^{2} = 0$: if $X _ {i} = \mu$ almost surely (finite variance ${0}$), then $s = 0$ almost surely, $T = 0/0$ is undefined, and $C = [\mu, \mu]$ has coverage $1 \ne 1 - \alpha$ for all $n$. (2) *Guarding* $\lbrace s = 0\rbrace$ *in finite samples*: When $F$ has atoms (e.g., $\mathop{\mathrm{Bernoulli}}\nolimits(1/2){}$), $ℙ _ {F}[s = 0] = 2^{-(n-1)} \gt 0$ at every finite $n \ge 2$, and on $\lbrace s = 0\rbrace \cap \lbrace\widehat{\mu} \ne \mu\rbrace$ the event $\lbrace\mu \in C\rbrace$ fails while $T$ divides by zero, so the fourth-to-fifth line equality in the first display holds only on $\lbrace s \gt 0\rbrace$. Because $0 \lt \sigma^{2} \lt \infty$, `Theorem 7.4` and `Theorem 7.7` yield $s^{2} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - (\bar{X} _ {n} - \mu)^{2}) \xrightarrow{p} \sigma^{2} \gt 0$, so $s \xrightarrow{p} \sigma \gt 0$ and $ℙ _ {F}[s = 0] \to 0$; setting $T = 0$ on $\lbrace s = 0\rbrace$ gives $\vert ℙ _ {F}[\mu \in C] - ℙ _ {F}[Z _ {\alpha/2} \le T \le Z _ {1-\alpha/2}]\vert \le ℙ _ {F}[s = 0] \to 0$. (3) *Studentization via Slutsky*: The Lindeberg–Lévy CLT (`Theorem 8.3`) gives $\sqrt{n}(\bar{X} _ {n} - \mu) \xrightarrow{d} \mathrm{N}(0, \sigma^{2})$, and combining this with $s \xrightarrow{p} \sigma \gt 0$ via part 3 of Slutsky's theorem (`Theorem 8.7`; van der Vaart (1998, Lemma 2.8)) yields $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s \xrightarrow{d} \mathrm{N}(0, 1)$. (4) *Lower-endpoint atom in* $G _ {n}$ *and higher-order error*: For a general CDF $G _ {n}(x \mid F) = ℙ _ {F}[T \le x]$, $ℙ _ {F}[Z _ {\alpha/2} \le T \le Z _ {1-\alpha/2}] = G _ {n}(Z _ {1-\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} \mid F) + ℙ _ {F}[T = Z _ {\alpha/2}]$. By Portmanteau CDF convergence at continuity points (`Definition 8.1`; van der Vaart (1998, Lemma 2.2)), continuity of $\Phi$ on $ℝ$ implies that for every ${\varepsilon \gt 0}$, $\limsup _ {n\to\infty}ℙ _ {F}[T = Z _ {\alpha/2}] \le \lim _ {n\to\infty}[G _ {n}(Z _ {\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} - \varepsilon \mid F)] = \Phi(Z _ {\alpha/2}) - \Phi(Z _ {\alpha/2} - \varepsilon) \to 0$ as ${\varepsilon \downarrow 0}$, proving $\lim _ {n\to\infty}ℙ _ {F}[\mu \in C] = \Phi(Z _ {1-\alpha/2}) - \Phi(Z _ {\alpha/2}) = 1 - \alpha$. (Under $F$ satisfying Hall's Cramér condition (2.54) on $(X, X^{2})$ (e.g., $X$ absolutely continuous) with $𝔼 _ {F}[X^{6}] \lt \infty$, skewness $\gamma = 𝔼 _ {F}[(X - \mu)^{3}]/\sigma^{3}$, and excess kurtosis $\kappa = 𝔼 _ {F}[(X - \mu)^{4}]/\sigma^{4} - 3$, Hall (1992, Section 2.6) gives (as does `Theorem 9.12` under its stronger moment conditions) the exact second-order coverage expansion $ℙ _ {F}[\mu \in C] = 1 - \alpha + 2n^{-1}q _ {2}(Z _ {1-\alpha/2})\phi(Z _ {1-\alpha/2}) + o(n^{-1})$ with $q _ {2}(z) = z\lbrace\frac{1}{12}\kappa(z^{2} - 3) - \frac{1}{18}\gamma^{2}(z^{4} + 2z^{2} - 3) - \frac{1}{4}(z^{2} + 1)\rbrace$ (Hall's last term $-\frac{1}{4}(z^{2} + 3)$ is for $\hat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$; the book's $s^{2}$ divides by $n - 1$, so the interval's studentized statistic is Hall's times $\sqrt{(n - 1)/n}$, which adds $z/2$ inside the braces), whereas symmetric $\text{percentile-}t$ bootstrap intervals achieve $O(n^{-2})$ two-sided coverage error; `hansen_2022_econometrics :: Theorem 10.15`.)

**Note.** Section 14.5 first rewrites coverage as a probability for the t-ratio, then takes the normal limit. T is the sample mean centered at its true mean and divided by its estimated standard error, as in Section 14.4. Phi is the standard normal CDF. Section 14.5 Confidence Intervals for the Sample Mean under non-Normal Sampling. Source passage: Ch_14/Ch_14.md, lines 129-133, 160-160; proof lines 135-158; manuscript p. 298.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L267-L475)
