[Probability and Statistics: records](../README.md) / [`ch13`](../ch13.md) / part 2 of 3

### Theorem 13.4

**Depends on:** Definition 13.9, Theorem 13.3

**Regime.** Random sample, real-valued parameter with a studentized estimator converging in distribution to standard normal as in (13.5).

**Delivers.** Asymptotic size at the selected level for upper-tail, lower-tail and two-sided tests of a scalar parameter.

**Statement.**
**Theorem 13.4** If (13.5) holds, then for $T=\left(\widehat{\theta}-\theta _ {0}\right) / s(\widehat{\theta})$

1. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta\gt\theta _ {0}$ rejects if $T\gt Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is the $1-\alpha$ quantile of the standard normal distribution.
2. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta\lt\theta _ {0}$ rejects if $T\lt Z _ {\alpha}$.
3. The asymptotic t test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ rejects if $\vert T\vert\gt Z _ {1-\alpha / 2}$.

These tests have asymptotic size $\alpha$.

**Proof.**
The same testing method applies to any real-valued hypothesis for which we can calculate a t-ratio. Let $\theta$ be a parameter of interest, $\widehat{\theta}$ its estimator, and $s(\widehat{\theta})$ its standard error. Under standard conditions

$$
    \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (13.5)
$$

Consequently under $ℍ _ {0}: \theta=\theta _ {0}$,

$$
    T=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

This implies that this t-statistic $T$ can be used identically as for the sample mean. Specifically, tests of $ℍ _ {0}$ compare $T$ with quantiles of the standard normal distribution.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, a sequence of measurable estimators $\widehat{\theta} = \widehat{\theta} _ {n}$ and standard errors $s(\widehat{\theta}) = s _ {n}$ satisfying $ℙ _ {F _ {0}}[s(\widehat{\theta}) \gt 0] \to 1$ under the null distribution $F _ {0}$ (with a measurable finite convention on $\lbrace s(\widehat{\theta}) \le 0\rbrace$), and that (13.5) holds **under $F _ {0}$** (where $\theta = \theta _ {0}$, typically via $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, V)$ with **strictly positive** asymptotic variance $V \gt 0$ and $\sqrt{n}\thinspace s(\widehat{\theta}) \xrightarrow{p} \sqrt{V} \gt 0$, so `Theorem 8.7` yields $T = (\widehat{\theta} - \theta _ {0})/s(\widehat{\theta}) \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$; compare `hansen_2022_econometrics :: Theorem 9.1`). In particular, when $\theta = h(\beta)$ is a smooth nonlinear functional estimated by $\widehat{\theta} = h(\widehat{\beta})$ via the delta method (`Theorem 8.11`), condition (13.5) requires the non-vanishing gradient condition $\nabla h(\beta _ {0})^{\prime}𝑽 _ {\beta}\nabla h(\beta _ {0}) \gt 0$—if $\nabla h(\beta _ {0}) = 0$ (for example $h(\beta) = \beta^{2}$ at $\beta _ {0} = 0$), $T \xrightarrow{d} \frac{1}{2}\vert\mathrm{N}(0, 1)\vert \ne \mathrm{N}(0, 1)$ and asymptotic size $\alpha$ fails (`hansen_2022_econometrics :: Theorem 9.2`). Under (13.5), continuity of the CDFs of $Z$ and $-Z$ on $ℝ$ and of $\vert Z\vert$ on $(0, \infty)$ together with `Definition 8.1` (van der Vaart (1998, Lemma 2.2)) and `Theorem 8.6` (van der Vaart (1998, Theorem 2.3)) yields $\lim _ {n \to \infty} ℙ _ {F _ {0}}[T \gt Z _ {1-\alpha}] = \lim _ {n \to \infty} ℙ _ {F _ {0}}[T \lt Z _ {\alpha}] = \lim _ {n \to \infty} ℙ _ {F _ {0}}[\vert T\vert \gt Z _ {1-\alpha/2}] = \alpha$.

**Note.** The preceding paragraph substitutes the null value into the studentized limit and applies the normal quantile rule used for a mean. Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 389-395; proof lines 375-387; manuscript p. 284-285.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L141-L196). Also: [`theorem_13_4_asymptoticSize`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L198-L232)

---

### Definition (13.10 likelihood ratio statistic for simple hypotheses)

**Depends on:** Definition 13.3, Definition (13.3 test statistic and critical value)

**Statement.**
Take the case of simple null and alternative hypotheses. The likelihood at the null and alternative are $L _ {n}\left(\theta _ {0}\right)$ and $L _ {n}\left(\theta _ {1}\right)$. If $L _ {n}\left(\theta _ {1}\right)$ is sufficiently larger than $L _ {n}\left(\theta _ {0}\right)$ this is evidence that $\theta _ {1}$ is more likely than $\theta _ {0}$. We can formalize this by defining a test statistic as the ratio of the two likelihood functions

$$
    \frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)} .
$$

A hypothesis test accepts $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right) \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right)\gt c$. Since we typically work with the log-likelihood function it is more convenient to take the logarithm of the above statistic. This results in the difference in the log-likelihoods. For historical reasons (and to simplify how critical values are often calculated) it is convenient to multiply this difference by 2. We therefore define the **likelihood ratio statistic** of two simple hypotheses as

$$
    \mathop{\mathrm{LR}}\nolimits _ {n}=2\left(\ell _ {n}\left(\theta _ {1}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

The test accepts $ℍ _ {0}$ if $\mathrm{LR} _ {n} \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt c$.

**Note (addendum).** Mathematical completion: Formally, let $P _ {0}, P _ {1}$ be any two probability laws on the $n$-observation measurable space $(𝒳^{n}, 𝒜)$; because $\mu := P _ {0} + P _ {1}$ is a finite positive measure ($\mu(𝒳^{n}) = 2$) dominating both $P _ {0} \ll \mu$ and $P _ {1} \ll \mu$ (Bass (2024, Definition 13.1)), the Radon-Nikodym theorem (Bass (2024, Theorem 13.4)) guarantees measurable densities $L _ {n}(\theta _ {0}) = dP _ {0}/d\mu \ge 0$ and $L _ {n}(\theta _ {1}) = dP _ {1}/d\mu \ge 0$ without assuming Lebesgue densities or mutual absolute continuity. On $\lbrace L _ {n}(\theta _ {0}) \gt 0,\thinspace L _ {n}(\theta _ {1}) \gt 0\rbrace$, $\mathrm{LR} _ {n} = 2(\ell _ {n}(\theta _ {1}) - \ell _ {n}(\theta _ {0})) = 2\log(L _ {n}(\theta _ {1})/L _ {n}(\theta _ {0})) \in ℝ$, and for any ratio cutoff $c _ {\mathrm{ratio}} \gt 0$, $L _ {n}(\theta _ {1})/L _ {n}(\theta _ {0}) \gt c _ {\mathrm{ratio}} \iff \mathrm{LR} _ {n} \gt c := 2\log c _ {\mathrm{ratio}}$ (so $c$ in $\mathrm{LR} _ {n} \gt c$ denotes the log-scale threshold $2\log c _ {\mathrm{ratio}} \in ℝ$, while $c _ {\mathrm{ratio}} = 0$ corresponds to $c = -\infty$). On boundary sets in $[-\infty, +\infty]$, set $\mathrm{LR} _ {n} = +\infty$ when $L _ {n}(\theta _ {0}) = 0 \lt L _ {n}(\theta _ {1})$ and $\mathrm{LR} _ {n} = -\infty$ when $L _ {n}(\theta _ {1}) = 0 \lt L _ {n}(\theta _ {0})$, noting $(P _ {0} + P _ {1})(\lbrace L _ {n}(\theta _ {0}) = L _ {n}(\theta _ {1}) = 0\rbrace) = 0$.

**Note.** Section 13.10 uses Lₙ for the sample likelihood and ℓₙ for its logarithm. Section 13.10 Likelihood Ratio Test for Simple Hypotheses. Source passage: Ch_13/Ch_13.md, lines 405-417; manuscript p. 285.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Theorem 13.5

**Depends on:** Definition 13.3, Definition 13.6, Definition 13.7, Definition (13.10 likelihood ratio statistic for simple hypotheses)

**Regime.** Simple null and simple alternative with joint densities and tests of equal size α, no moment condition.

**Delivers.** Greatest power among tests with the same size.

**Statement.**
**Theorem 13.5** **Neyman-Pearson Lemma**. Among all tests of a simple null hypothesis against a simple alternative hypothesis with size $\alpha$, the likelihood ratio test has the greatest power.

**Proof.**
Write the joint density of the observations as $f(x \mid \theta)$ for $x \in ℝ^{n m}$. The likelihood function is $L _ {n}(\theta)=f(X \mid \theta)$. We are testing the simple null $ℍ _ {0}: \theta=\theta _ {0}$ against the simple alternative $ℍ _ {1}: \theta=\theta _ {1}$ given a fixed significance level $\alpha$. The likelihood ratio test rejects $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right)\gt c$ where $c$ is selected so that

$$
    ℙ\left[\left.\frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)}\gt c \right\rvert\thinspace \theta _ {0}\right]=\alpha .
$$

Let $\left.\psi _ {a}(x)=\mathbb{1}\left\lbrace f\left(x \mid \theta _ {1}\right)\right)\gt c f\left(x \mid \theta _ {0}\right)\right\rbrace$ be the likelihood ratio test function. That is, $\psi _ {a}(X)=1$ when the likelihood ratio test rejects and $\psi _ {a}(X)=0$ otherwise. Let $\psi _ {b}(x)$ be the test function for any other test with size $\alpha$. Since both tests have size $\alpha$

$$
    ℙ\left[\psi _ {a}(X)=1 \mid \theta _ {0}\right]=ℙ\left[\psi _ {b}(X)=1 \mid \theta _ {0}\right]=\alpha .
$$

We can write this as

$$
    \int \psi _ {a}(x) f\left(x \mid \theta _ {0}\right) d x=\int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x=\alpha . \qquad (13.6)
$$

The power of the likelihood ratio test is

$$
    \begin{aligned}
    ℙ\left[\left.\frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)}\gt c \right\rvert\thinspace \theta _ {1}\right] & =\int \psi _ {a}(x) f\left(x \mid \theta _ {1}\right) d x \cr
    & =\int \psi _ {a}(x) f\left(x \mid \theta _ {1}\right) d x-c\left(\int \psi _ {a}(x) f\left(x \mid \theta _ {0}\right) d x-\int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x\right) \cr
    & =\int \psi _ {a}(x)\left(f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\right) d x+c \int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x \cr
    & \geq \int \psi _ {b}(x)\left(f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\right) d x+c \int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x \cr
    & =\int \psi _ {b}(x) f\left(x \mid \theta _ {1}\right) d x \cr
    & =\pi _ {b}\left(\theta _ {1}\right) .
    \end{aligned}
$$

The second equality uses (13.6). The inequality in line four holds because if $f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\gt0$ then $\psi _ {a}(x)=1 \geq \psi _ {b}(x)$. If $f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\lt0$ then $\psi _ {a}(x)=0 \geq-\psi _ {b}(x)$. The final expression (line six) is the power of the test $\psi _ {b}$. This shows that the power of the likelihood ratio test is greater than the power of the test $\psi _ {b}$. This means that the LR test has higher power than any other test with the same size.

**Note (printed slip).** The indicator definition prints an extra closing parenthesis after the first density. The comparison is between the two densities.

**Note (addendum).** Mathematical completion (general measure-theoretic Neyman-Pearson Lemma; Neyman and Pearson (1933); Lehmann and Romano (2005, Theorem 3.2.1)): The printed proof assumes Lebesgue densities on $ℝ^{n m}$, assumes a non-randomized cutoff $c$ achieves exact size $ℙ _ {\theta _ {0}}[f(X \mid \theta _ {1}) \gt c f(X \mid \theta _ {0})] = \alpha$ (which fails whenever the likelihood ratio has atoms: for $X \sim \mathrm{Bernoulli}(\theta)$ with $n = 1$, $\theta _ {0} = 0.5$, $\theta _ {1} = 0.8$, and $\alpha = 0.05$, $ℙ _ {\theta _ {0}}[f _ {1}(X) \gt c f _ {0}(X)] \in \lbrace0, 0.5, 1\rbrace$ never equals ${0.05}$), omits the boundary event $\lbrace f _ {1} = c f _ {0}\rbrace$ in line 4, and compares only against $\text{exact-size-}\alpha$ indicator tests rather than all randomized $\text{level-}\alpha$ tests. *General Radon-Nikodym formulation and complete proof*: Let $P _ {0}, P _ {1}$ be **arbitrary** probability measures on any measurable space $(𝒳, 𝒜)$. Define the finite dominating measure $\mu := P _ {0} + P _ {1}$; since $P _ {0} \ll \mu$ and $P _ {1} \ll \mu$, Bass (2024, Theorem 13.4) yields measurable Radon-Nikodym densities $f _ {0} = dP _ {0}/d\mu \ge 0$ and $f _ {1} = dP _ {1}/d\mu \ge 0$. Consider all measurable (possibly randomized) tests $\phi : 𝒳 \to [0, 1]$. For $\alpha \in (0, 1)$, $R(t) := P _ {0}(\lbrace f _ {1} \gt t f _ {0}\rbrace)$ ($t \ge 0$) is nonincreasing and right-continuous by continuity of $P _ {0}$ from below (as $t \downarrow t _ {0}$ the sets $\lbrace f _ {1} \gt t f _ {0}\rbrace$ increase to $\lbrace f _ {1} \gt t _ {0} f _ {0}\rbrace$), with $\lim _ {t \to \infty} R(t) = P _ {0}(\lbrace f _ {0} = 0, f _ {1} \gt 0\rbrace) = \int _ {\lbrace f _ {0}=0, f _ {1}\gt0\rbrace} f _ {0}\thinspace d\mu = 0$; hence $k := \inf\lbrace t \ge 0 : R(t) \le \alpha\rbrace \in [0, \infty)$ is finite and satisfies $R(k) \le \alpha \le P _ {0}(\lbrace f _ {1} \ge k f _ {0}\rbrace)$ (if $k = 0$, $P _ {0}(\lbrace f _ {1} \ge 0\rbrace) = 1 \gt \alpha$; if $k \gt 0$, $\lim _ {m \to \infty} R(k - 1/m) = P _ {0}(\lbrace f _ {1} \ge k f _ {0}\rbrace) \ge \alpha$ since $P _ {0}(\lbrace f _ {0} = 0\rbrace) = 0$). Define $\phi _ {\mathrm{NP}}(x) = 1$ on $\lbrace f _ {1}(x) \gt k f _ {0}(x)\rbrace$ (note $\lbrace f _ {0} = 0 \lt f _ {1}\rbrace \subseteq \lbrace f _ {1} \gt k f _ {0}\rbrace$ since $k \ge 0$, avoiding division by zero), $\phi _ {\mathrm{NP}}(x) = 0$ on $\lbrace f _ {1}(x) \lt k f _ {0}(x)\rbrace$, and constant boundary randomization $\phi _ {\mathrm{NP}}(x) = \gamma$ on $\lbrace f _ {1}(x) = k f _ {0}(x)\rbrace$, where $\gamma = 0$ if $P _ {0}(\lbrace f _ {1} = k f _ {0}\rbrace) = 0$ and $\gamma = (\alpha - R(k))/P _ {0}(\lbrace f _ {1} = k f _ {0}\rbrace) \in [0, 1]$ otherwise; then $𝔼 _ {P _ {0}}[\phi _ {\mathrm{NP}}] = \int \phi _ {\mathrm{NP}} f _ {0}\thinspace d\mu = \alpha$. For **any** $\text{level-}\alpha$ measurable test $\phi : 𝒳 \to [0, 1]$ ($\int \phi f _ {0}\thinspace d\mu \le \alpha$), the pointwise inequality $(f _ {1}(x) - k f _ {0}(x))(\phi _ {\mathrm{NP}}(x) - \phi(x)) \ge 0$ holds for **every** $x \in 𝒳$ (when $f _ {1} \gt k f _ {0}$, $\phi _ {\mathrm{NP}} = 1 \ge \phi$; when $f _ {1} \lt k f _ {0}$, $\phi _ {\mathrm{NP}} = 0 \le \phi$; when $f _ {1} = k f _ {0}$, the first factor is ${0}$). Integrating with respect to $\mu$ and using $k \ge 0$ yields $𝔼 _ {P _ {1}}[\phi _ {\mathrm{NP}}] - 𝔼 _ {P _ {1}}[\phi] = \int (\phi _ {\mathrm{NP}} - \phi)f _ {1}\thinspace d\mu \ge k\int (\phi _ {\mathrm{NP}} - \phi)f _ {0}\thinspace d\mu = k(\alpha - 𝔼 _ {P _ {0}}[\phi]) \ge 0$, establishing optimality over all $\text{level-}\alpha$ tests. Moreover (*necessity/uniqueness*), if a $\text{level-}\alpha$ test $\phi$ attains $𝔼 _ {P _ {1}}[\phi] = 𝔼 _ {P _ {1}}[\phi _ {\mathrm{NP}}]$, the nonnegative integrand $(f _ {1} - k f _ {0})(\phi _ {\mathrm{NP}} - \phi)$ must vanish $\mu$-a.e., so $\phi = \phi _ {\mathrm{NP}}$ $(P _ {0} + P _ {1})$-a.e. on $\lbrace f _ {1} \ne k f _ {0}\rbrace$ (and if $k \gt 0$, $𝔼 _ {P _ {0}}[\phi] = \alpha$).

**Note.** The argument on folio 286 precedes the theorem. It equates the null rejection probabilities and compares the two integrals under the alternative. Section 13.11 Neyman-Pearson Lemma. Source passage: Ch_13/Ch_13.md, lines 486-486; proof lines 453-484; manuscript p. 287.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy and Egon S. Pearson (1933): “On the problem of the most efficient tests of statistical hypotheses,” *Philosophical Transactions of the Royal Society of London, Series A*, 231, 289-337. · [DOI 10.1098/rsta.1933.0009](https://doi.org/10.1098/rsta.1933.0009)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L564-L587). Also: [`theorem_13_5_necessity`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L589-L613)

---

### Result (13.11 most powerful normal mean test)

**Depends on:** Theorem 13.5, Example (13.10 normal mean known variance)

**Regime.** Normal sampling with known variance, simple null and a fixed larger mean under the simple alternative, tests of equal size.

**Delivers.** Most powerful one-sided known-variance t test for the specified alternative.

**Statement.**
In the previous section we found that in the normal sampling model with known variance the LR test of simple hypotheses is identical to a t test using a known variance. The Neyman-Pearson Lemma shows that the latter is the most powerful test of this hypothesis in this model.

**Proof.**
The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$, which is the same as rejecting if

$$
    T=\sqrt{n}\left(\frac{\bar{X} _ {n}-\theta _ {0}}{\sigma}\right)\gt b
$$

for some $b$. Set $b=Z _ {1-\alpha}$ so that

$$
    ℙ\left[T\gt Z _ {\alpha} \mid \theta _ {0}\right]=1-\Phi\left(Z _ {1-\alpha}\right)=\alpha .
$$

We find that the likelihood ratio test of simple hypotheses for the normal model with known variance is identical to a t-test with known variance.

**Note (printed slip).** In the proof, the null rejection probability prints ℙ[T > Zα &#124; θ₀] on the left; read ℙ[T > Z₁₋α &#124; θ₀], matching b = Z₁₋α and 1 − Φ(Z₁₋α).

**Note (addendum).** Mathematical completion: Requires $(X _ {1}, \dots, X _ {n})$ i.i.d. $\mathrm{N}(\theta, \sigma^{2})$ with known ${\sigma \gt 0}$, fixed $\theta _ {1} \gt \theta _ {0}$, and $\alpha \in (0, 1)$ (van der Vaart (1998, Proposition 15.2)). Because $T = \sqrt{n}(\bar{X} _ {n} - \theta _ {0})/\sigma \sim \mathrm{N}(0, 1)$ under $\theta _ {0}$ is atomless, the Neyman-Pearson boundary event $\lbrace L _ {n}(\theta _ {1}) = k L _ {n}(\theta _ {0})\rbrace = \lbrace T = Z _ {1-\alpha}\rbrace$ has $(P _ {\theta _ {0}}^{\otimes n} + P _ {\theta _ {1}}^{\otimes n})$-measure zero, so no boundary randomization ($\gamma$) is needed in `Theorem 13.5` and $\psi(X) = \mathbb{1}\lbrace T \gt Z _ {1-\alpha}\rbrace$ is the unique (up to Lebesgue-null sets) most powerful test among all—including $\text{randomized—level-}\alpha$ tests of $ℍ _ {0} : \theta = \theta _ {0}$ against $ℍ _ {1} : \theta = \theta _ {1}$.

**Note.** The end of the normal example in Section 13.10 establishes the identical rejection rule. The statement then applies the Neyman-Pearson Lemma to that rule. Section 13.11 Neyman-Pearson Lemma. Source passage: Ch_13/Ch_13.md, lines 490-490; proof lines 435-447; manuscript p. 287.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L615-L780)

---

### Definition (13.12 two-sided likelihood ratio test)

**Depends on:** Definition 13.4

**Statement.**
We now consider two-sided alternatives $ℍ _ {1}: \theta \neq \theta _ {0}$. The log-likelihood under $ℍ _ {1}$ is the unrestricted maximum. Let $\widehat{\theta}$ be the MLE which maximizes $\ell _ {n}(\theta)$. Then the maximized likelihood is $\ell _ {n}(\widehat{\theta})$. The likelihood ratio statistic of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is twice the difference in the maximized log-likelihoods

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

The test accepts $ℍ _ {0}$ if $\mathrm{LR} _ {n} \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt c$.

**Note (printed slip).** The paragraph calls ℓₙ at the MLE the maximized likelihood. The expression and test use the maximized log-likelihood.

**Note (addendum).** Mathematical completion: Well-posedness requires $\theta _ {0} \in \Theta$ with $\ell _ {n}(\theta _ {0}) \in ℝ$; more generally, even when an unconstrained MLE $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta)$ fails to exist or is non-unique, one defines $\mathrm{LR} _ {n} := 2(\sup _ {\theta \in \Theta} \ell _ {n}(\theta) - \ell _ {n}(\theta _ {0})) \in [0, \infty]$ (compare `hansen_2022_econometrics :: Definition (9.11 criterion-based statistic)`). Note two exact finite-sample properties: (1) since $\theta _ {0} \in \Theta$, $\sup _ {\theta \in \Theta} \ell _ {n}(\theta) \ge \ell _ {n}(\theta _ {0})$, so $\mathrm{LR} _ {n} \ge 0$ identically (and whenever $\theta \mapsto \ell _ {n}(\theta)$ is continuous at a non-isolated point $\theta _ {0} \in \Theta$, $\sup _ {\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace} \ell _ {n}(\theta) = \sup _ {\theta \in \Theta} \ell _ {n}(\theta){}$); and (2) for any bijection $g : \Theta \to \Phi$ defining $\ell _ {n}^{\ast}(\phi) := \ell _ {n}(g^{-1}(\phi))$, $\sup _ {\phi \in \Phi} \ell _ {n}^{\ast}(\phi) - \ell _ {n}^{\ast}(g(\theta _ {0})) = \sup _ {\theta \in \Theta} \ell _ {n}(\theta) - \ell _ {n}(\theta _ {0})$, so $\mathrm{LR} _ {n}$ is identically invariant to reparameterizations in every finite sample.

**Note.** Section 13.10 introduces ℓₙ as the sample log-likelihood. Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 494-500; manuscript p. 287.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (13.12 one-sided likelihood ratio test)

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Statement.**
The test against one-sided alternatives is a bit less intuitive, combining a comparison of the log-likelihoods with an inequality check on the coefficient estimates. Let $\widehat{\theta} _ {+}$ be the maximizer of $\ell _ {n}(\theta)$ over $\theta \geq \theta _ {0}$. In general

$$
    \widehat{\theta} _ {+}= \begin{cases}\widehat{\theta} & \text { if } \widehat{\theta}\gt\theta _ {0} \cr \theta _ {0} & \text { if } \widehat{\theta} \leq \theta _ {0} .\end{cases}
$$

The maximized log likelihood is defined similarly, so the likelihood ratio statistic is

$$
    \begin{aligned}
    \mathrm{LR} _ {n}^{+} & =2\left(\ell _ {n}\left(\widehat{\theta} _ {+}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) \cr
    & =\left\lbrace\begin{array}{cc}
    2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) & \text { if } \widehat{\theta}\gt\theta _ {0} \cr
    0 & \text { if } \widehat{\theta} \leq \theta _ {0}
    \end{array}\right. \cr
    & =\mathrm{LR} _ {n} \mathbb{1}\left\lbrace\widehat{\theta}\gt\theta _ {0}\right\rbrace .
    \end{aligned}
$$

The test rejects if $\mathrm{LR} _ {n}^{\ast}\gt c$, thus if $\mathrm{LR} _ {n}\gt c$ and $\widehat{\theta}\gt\theta _ {0}$.

**Note (printed slip).** The decision rule prints LRₙ* after defining LRₙ⁺. The rule uses the one-sided statistic LRₙ⁺.

**Note (addendum).** Mathematical completion: Three mathematical conditions are omitted here: (1) *Quasiconcavity / unimodality for* $\widehat{\theta} _ {+}$: For a scalar parameter $\theta \in \Theta \subseteq ℝ$, the piecewise identity $\widehat{\theta} _ {+} := \mathop{\mathrm{argmax}}\nolimits _ {\theta \ge \theta _ {0}} \ell _ {n}(\theta) = \max\lbrace\widehat{\theta}, \theta _ {0}\rbrace$ (and hence $\mathrm{LR} _ {n}^{+} = \mathrm{LR} _ {n}\mathbb{1}\lbrace\widehat{\theta} \gt \theta _ {0}\rbrace$) requires $\ell _ {n}$ to be **quasiconcave** (unimodal) on $\Theta$, so $\widehat{\theta} \le \theta _ {0}$ implies $\ell _ {n}$ is nonincreasing on $[\theta _ {0}, \infty) \cap \Theta$. Without unimodality it fails: if $\theta _ {0} = 0$ and a bimodal log-likelihood satisfies $\ell _ {n}(-2) = 10$ (so $\widehat{\theta} = -2 \le 0$), $\ell _ {n}(0) = 0$, and $\ell _ {n}(2) = 9$, then $\sup _ {\theta \ge 0} \ell _ {n}(\theta) \ge 9 \gt \ell _ {n}(0)$, so $2(\sup _ {\theta \ge 0} \ell _ {n}(\theta) - \ell _ {n}(0)) \ge 18 \ne 0 = \mathrm{LR} _ {n}\mathbb{1}\lbrace\widehat{\theta} \gt 0\rbrace$. (2) *Nonnegative threshold* $c \ge 0$: Equivalence of $\lbrace\mathrm{LR} _ {n}^{+} \gt c\rbrace$ with $\lbrace\mathrm{LR} _ {n} \gt c \text{ and } \widehat{\theta} \gt \theta _ {0}\rbrace$ requires $c \ge 0$ (if $c \lt 0$, $\mathrm{LR} _ {n}^{+} = 0 \gt c$ would reject when $\widehat{\theta} \le \theta _ {0}$). (3) *Chi-bar-squared asymptotic null distribution* (Chernoff (1954, Theorem 1); van der Vaart (1998, Example 16.9)): Under regular scalar MLE conditions (`Theorem 13.6` with $m = 1$) at $\theta = \theta _ {0}$, $\mathrm{LR} _ {n}^{+} = (\max\lbrace T, 0\rbrace)^{2} + o _ {p}(1) \xrightarrow{d} (\max\lbrace Z, 0\rbrace)^{2} \sim \frac{1}{2}\delta _ {0} + \frac{1}{2}\chi _ {1}^{2}$ ($Z \sim \mathrm{N}(0, 1){}$), so for $\alpha \in (0, 1/2)$ solving $ℙ[(\max\lbrace Z, 0\rbrace)^{2} \gt c] = 1 - \Phi(\sqrt{c}) = \alpha$ gives the asymptotic $\text{size-}\alpha$ critical value $c = Z _ {1-\alpha}^{2} = q _ {1-2\alpha}(\chi _ {1}^{2})$ rather than $q _ {1-\alpha}(\chi _ {1}^{2})$.

**Note.** Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 508-527; manuscript p. 288.

**Note (references).** (1) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 13.6

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition 13.9

**Regime.** Simple null is true, parametric likelihood with a vector parameter and a Hessian variance estimator, large sample, no moment condition stated.

**Delivers.** Asymptotic chi-square law of the likelihood ratio and asymptotic size α for the chi-square critical value.

**Statement.**
**Theorem 13.6** For simple null hypotheses, under $ℍ _ {0}$

$$
    \mathrm{LR} _ {n}=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)+o _ {p}(1) \underset{d}{\longrightarrow} \chi _ {m}^{2} .
$$

The test "Reject $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt q _ {1-\alpha}$", the latter the $1-\alpha$ quantile of the $\chi _ {m}^{2}$ distribution, has asymptotic size $\alpha$.

**Proof.**
An asymptotic approximation shows that the likelihood ratio of a simple null against a composite alternative is similar to a t test. This can be seen by taking a Taylor series expansion. Let $\theta \in ℝ^{k}$.

The likelihood ratio statistic is

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

Take a second order Taylor series approximation to $\ell _ {n}\left(\theta _ {0}\right)$ about the MLE $\widehat{\theta}$:

$$
    \ell _ {n}\left(\theta _ {0}\right) \simeq \ell _ {n}(\widehat{\theta})+\frac{\partial}{\partial \theta} \ell _ {n}(\widehat{\theta})^{\prime}\left(\widehat{\theta}-\theta _ {0}\right)+\frac{1}{2}\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\widehat{\theta})\left(\widehat{\theta}-\theta _ {0}\right) .
$$

The first-order condition for the MLE is $\frac{\partial}{\partial \theta} \ell _ {n}(\widehat{\theta})=0$ so the second term on the RHS is zero. The second derivative of the log-likelihood is the negative inverse of the Hessian estimator $\widehat{𝑽}$ of the asymptotic variance of $\widehat{\theta}$. Thus the above expression can be written as

$$
    \ell _ {n}\left(\theta _ {0}\right) \simeq \ell _ {n}(\widehat{\theta})-\frac{1}{2}\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

Inserted into the formula for the likelihood ratio statistic we have

$$
    \mathrm{LR} _ {n} \simeq\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

As $n \rightarrow \infty$ this converges in distribution to a $\chi _ {m}^{2}$ distribution, where $m$ is the dimension of $\theta$.

This means that the critical value should be the $1-\alpha$ quantile of the $\chi _ {m}^{2}$ distribution for asymptotically correct size.

**Note (printed slip).** The first-order Taylor term uses θ̂ − θ₀ in expanding at θ̂. Its increment is θ₀ − θ̂, and the score at the expansion point is zero.

**Note (addendum).** Mathematical completion (Wilks (1938); Wald (1943); Rao (1948); van der Vaart (1998, Theorem 16.7); Newey and McFadden (1994, Theorem 9.2)): First note three notation/sign conventions in the printed derivation: (i) the parameter dimension written $k$ in the opening sentence equals $m \ge 1$ in the limit $\chi _ {m}^{2}$; (ii) in the Taylor expansion of $\ell _ {n}(\theta _ {0})$ about $\widehat{\theta}$, the linear increment is $(\theta _ {0} - \widehat{\theta})$ rather than $(\widehat{\theta} - \theta _ {0})$, which vanishes identically once $\frac{\partial}{\partial \theta}\ell _ {n}(\widehat{\theta}) = 0$ is imposed; and (iii) since $\ell _ {n}(\theta) = \sum _ {i=1}^{n}\log f(X _ {i} \mid \theta)$ is unnormalized, $\widehat{𝑽} := (-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}}\ell _ {n}(\widehat{\theta}))^{-1} = (n\widehat{ℋ} _ {\theta})^{-1}$ is the estimated **sampling covariance** of $\widehat{\theta}$ ($n\widehat{𝑽} = \widehat{𝑽} _ {1} \xrightarrow{p} ℐ(\theta _ {0})^{-1}$ in `Definition (10.15 sample Hessian estimator)` and `Theorem 10.11`). *Complete proof under correct specification*: Assume the regular i.i.d. MLE hypotheses of `Theorem 10.9` at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$, $\log f(X \mid \cdot) \in C^{2}(𝒩)$ on a convex open neighborhood $𝒩 \subseteq \Theta$ of $\theta _ {0}$, positive definite Fisher information equal to expected Hessian $ℐ(\theta _ {0}) = ℋ(\theta _ {0}) \gt 0$ (`Theorem 10.5`), $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ (`Theorem 10.8`), and locally uniform Hessian consistency $\sup _ {\Vert\theta - \theta _ {0}\Vert \le \delta _ {n}}\Vert ℋ _ {n}(\theta) - ℋ(\theta _ {0})\Vert \xrightarrow{p} 0$ ($\delta _ {n} \downarrow 0$) for $ℋ _ {n}(\theta) := -\frac{1}{n}\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}}\ell _ {n}(\theta)$. Then $E _ {n} := \lbrace\widehat{\theta} \in 𝒩,\thinspace \frac{\partial}{\partial \theta}\ell _ {n}(\widehat{\theta}) = 0,\thinspace ℋ _ {n}(\widehat{\theta}) \gt 0\rbrace$ satisfies $ℙ _ {\theta _ {0}}[E _ {n}] \to 1$. On $E _ {n}$, second-order Taylor expansion with exact mean-value point $\bar{\theta} _ {n} = \widehat{\theta} + \tau _ {n}(\theta _ {0} - \widehat{\theta})$ ($\tau _ {n} \in [0, 1]$) gives $\mathrm{LR} _ {n} = 2(\ell _ {n}(\widehat{\theta}) - \ell _ {n}(\theta _ {0})) = Z _ {n}^{\prime}ℋ _ {n}(\bar{\theta} _ {n})Z _ {n}$ where $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ(\theta _ {0})^{-1})$. Since $\Vert\bar{\theta} _ {n} - \theta _ {0}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert = O _ {p}(n^{-1/2})$, both $ℋ _ {n}(\bar{\theta} _ {n})$ and $\widehat{ℋ} _ {\theta} = ℋ _ {n}(\widehat{\theta})$ converge in probability to $ℐ(\theta _ {0}) \gt 0$; thus for the Wald statistic $W _ {n} := (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽}^{-1}(\widehat{\theta} - \theta _ {0}) = Z _ {n}^{\prime}\widehat{ℋ} _ {\theta}Z _ {n}$ (`hansen_2022_econometrics :: Definition (9.9 Wald statistic)`, `hansen_2022_econometrics :: Theorem 9.2`), $\vert\mathrm{LR} _ {n} - W _ {n}\vert \le \Vert Z _ {n}\Vert^{2}\thinspace\Vert ℋ _ {n}(\bar{\theta} _ {n}) - \widehat{ℋ} _ {\theta}\Vert = O _ {p}(1)o _ {p}(1) = o _ {p}(1)$ (and likewise for Rao's score statistic $\mathrm{LM} _ {n} := (\frac{1}{\sqrt{n}}\frac{\partial}{\partial\theta}\ell _ {n}(\theta _ {0}))^{\prime}ℋ _ {n}(\theta _ {0})^{-1}(\frac{1}{\sqrt{n}}\frac{\partial}{\partial\theta}\ell _ {n}(\theta _ {0})) = W _ {n} + o _ {p}(1)$; `hansen_2022_econometrics :: Definition (9.16 score statistic)`). By `Theorem 8.6`, `Theorem 8.7`, and `Theorem 5.23`, $W _ {n} \xrightarrow{d} Z^{\prime}ℐ(\theta _ {0})Z \sim \chi _ {m}^{2}$, so $\mathrm{LR} _ {n} \xrightarrow{d} \chi _ {m}^{2}$ and continuity of the $\chi _ {m}^{2}$ CDF gives $ℙ _ {\theta _ {0}}[\mathrm{LR} _ {n} \gt q _ {1-\alpha}] \to \alpha$. Under Pitman local alternatives $\theta _ {n} = \theta _ {0} + h/\sqrt{n}$, $\mathrm{LR} _ {n}, W _ {n}, \mathrm{LM} _ {n} \xrightarrow{d} \chi _ {m}^{2}(h^{\prime}ℐ(\theta _ {0})h)$ (van der Vaart (1998, Theorem 16.7); Newey and McFadden (1994, Theorem 9.2); `hansen_2022_econometrics :: Theorem 9.11`), while under any fixed $\theta _ {1} \ne \theta _ {0}$ with $\ell(\theta _ {0}) \lt \ell(\theta _ {1})$ (`Theorem 10.12`), $n^{-1}\mathrm{LR} _ {n} \xrightarrow{p} 2(\ell(\theta _ {1}) - \ell(\theta _ {0})) \gt 0$ so power ${\to 1}$. *Breakdown under misspecification*: If the parametric model is misspecified so the Information Matrix Equality fails ($ℐ(\theta _ {0}) \ne ℋ(\theta _ {0})$ at the pseudo-true $\theta _ {0}$, `Theorem 10.15`), `Theorem 10.16` (`hansen_2022_econometrics :: Theorem 22.4`; White (1982, Theorem 3.2)) gives $Z _ {n} \xrightarrow{d} Z _ {\ast} \sim \mathrm{N}(0, ℋ(\theta _ {0})^{-1}ℐ(\theta _ {0})ℋ(\theta _ {0})^{-1})$, so $\mathrm{LR} _ {n} = Z _ {n}^{\prime}ℋ _ {n}(\bar{\theta} _ {n})Z _ {n} \xrightarrow{d} Z _ {\ast}^{\prime}ℋ(\theta _ {0})Z _ {\ast} \stackrel{d}{=} \sum _ {j=1}^{m}\lambda _ {j}U _ {j}^{2}$ ($U _ {j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$; Kent (1982, Theorem 3.1)), where $\lambda _ {1}, \dots, \lambda _ {m} \ge 0$ are the eigenvalues of $ℋ(\theta _ {0})^{-1/2}ℐ(\theta _ {0})ℋ(\theta _ {0})^{-1/2}$ (which equals $\chi _ {m}^{2}$ iff $ℐ(\theta _ {0}) = ℋ(\theta _ {0}){}$), whereas the sandwich-robust Wald statistic $n(\widehat{\theta} - \theta _ {0})^{\prime}(\widehat{ℋ} _ {\theta}^{-1}\widehat{ℐ} _ {\theta}\widehat{ℋ} _ {\theta}^{-1})^{-1}(\widehat{\theta} - \theta _ {0})$ (`Definition (10.19 robust covariance and standard errors)`, `Theorem 10.17`, $ℐ(\theta _ {0}) \gt 0$) retains its $\chi _ {m}^{2}$ limit.

**Note.** Section 13.13 derives the quadratic approximation by Taylor expansion about the MLE and uses its limiting distribution to choose the critical value. Section 13.13 Likelihood Ratio and t tests. Source passage: Ch_13/Ch_13.md, lines 563-569; proof lines 533-561; manuscript p. 289.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kent, John T. (1982): “Robust properties of likelihood ratio tests,” *Biometrika*, 69, 19-27. · [DOI 10.1093/biomet/69.1.19](https://doi.org/10.1093/biomet/69.1.19) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) Rao, C. Radhakrishna (1948): “Large sample tests of statistical hypotheses concerning several parameters with applications to problems of estimation,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 44, 50-57. · [DOI 10.1017/s0305004100023987](https://doi.org/10.1017/s0305004100023987) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (6) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3) (7) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526) (8) Wilks, S. S. (1938): “The large-sample distribution of the likelihood ratio for testing composite hypotheses,” *The Annals of Mathematical Statistics*, 9, 60-62. · [DOI 10.1214/aoms/1177732360](https://doi.org/10.1214/aoms/1177732360)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L951-L1020). Added: the density is positive at every observation and at every parameter value, also outside the parameter space. So its support cannot depend on the parameter. Also: [`theorem_13_6_bridge_dqm`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L149-L294), [`theorem_13_6_bridge_envelope`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L67-L127), [`theorem_13_6_bridge_asymptoticallyLinear`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L634-L809), [`theorem_13_6_bridge_hessian`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L382-L520), [`theorem_13_6`](../../../lean/Hansen_PSE/Ch13/LikelihoodRatioTests.lean#L114-L411)

---

[Previous part](part_01.md) · [Next part](part_03.md)
