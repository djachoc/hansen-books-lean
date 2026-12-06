[Probability and Statistics: records](../README.md) / [`ch11`](../ch11.md) / part 2 of 3

### Theorem 11.1

**Depends on:** Definition 10.6, Theorem 10.6

**Regime.** i.i.d. observations from any finite-variance distribution, with unbiasedness over that entire class.

**Delivers.** Finite-sample lower bound σ²/n on the variance of every such unbiased mean estimator.

**Statement.**
**Theorem 11.1** If $\widetilde{\mu}$ is unbiased for $\mu$ for all distributions with a finite variance then $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \geq n^{-1} \sigma^{2}$.

**Proof.**
We complete this section with a proof of Theorem 11.1 under simplified assumptions. If desired, the argument is can be skipped without any loss of flow.

For simplicity, assume that $X$ has a distribution $F(x)$ with $\text{density}{ }^{1}$ $f(x)$ which has $\text{bounded}{ }^{2}$ support $𝒳$. Without loss of generality assume that the true mean satisfies $𝔼[X]=0$.

${ }^{1}$ The assumption of a density can be replaced by a derivation using the Radon-Nikodym derivative of the distribution function, which applies to all distributions.

${ }^{2}$ The assumption of bounded support can be replaced by a technical argument involving truncation and limits.

Define the auxiliary density function

$$
    f _ {\mu}(x)=f(x)\left(1+\frac{x \mu}{\sigma^{2}}\right) . \qquad (11.2)
$$

Since $X$ has bounded support $𝒳$ there is a set $B$ such that $f _ {\mu}(x) \geq 0$ for all $\mu \in B$ and $x \in 𝒳$. You can check that $\int _ {𝒳} f _ {\mu}(x) d x=1$, so $f _ {\mu}(x)$ is a valid density function. Over $\mu \in B, f _ {\mu}$ is a parametric family of density functions with associated distribution functions $F _ {\mu}$. Since $F _ {0}=F$, the parametric family $F _ {\mu}$ is correctly-specified with true parameter value $\mu _ {0}=0$.

To illustrate, Figure 11.1(a) displays an example density $f(x)=(3 / 4)\left(1-x^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\mu}(x)=f(x)(1+x)$. We can see how the auxiliary density is a tilted version of the original density $f(x)$.

Let $𝔼 _ {\mu}$ denote expectation with respect to the auxiliary density. Since $\int _ {𝒳} x f(x) d x=0$ and $\int _ {𝒳} x^{2} f(x) d x=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\mu}[X]=\int _ {𝒳} x f _ {\mu}(x) d x=\int _ {𝒳} x f(x) d x+\int _ {𝒳} x^{2} f(x) d x \mu / \sigma^{2}=\mu .
$$

Thus the auxiliary density has expectation $\mu$. In Figure 11.1(a), the mean of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, since the density has been tilted to the right. You can also show that the auxiliary density has a finite variance.

To summarize, the auxiliary model $F _ {\mu}$ is a regular parametric family over $\mu \in B$ with the properties that its expectation is $\mu$, its variance is finite, the true value $\mu _ {0}$ lies in the interior of $B$, and the support of the density does not depend on $\mu$. To visualize, Figure 11.1(b) displays $𝐅 _ {2}$, the space of distributions with a finite variance, by the large circle. The dot indicates the true distribution $F=F _ {0}$. The curved line represents the distribution family $F _ {\mu}$. This family $F _ {\mu}$ is a sliver in the general space of distributions $𝐅 _ {2}$ but includes the true distribution $F$.

Now, let $\widetilde{\mu}$ be an estimator for $\mu$ which (as stated in the assumptions) is unbiased for all distributions with a finite variance (the large circle in Figure 11.1(b)). This means that $\widetilde{\mu}$ is unbiased over the subset $F _ {\mu}$ (the curve in Figure 11.1(b)) as it is a strict subset.

The likelihood score of the auxiliary model is

$$
    S=\left.\frac{\partial}{\partial \mu}\left(\log f(X)+\log \left(1+\frac{X \mu}{\sigma^{2}}\right)\right)\right\vert _ {\mu=0}=\frac{X}{\sigma^{2}} .
$$

*[Figure 11.1: image not reproduced; see manuscript p. 233.]*

(a) True and Auxiliary Densities

(b) Space of Distribution Functions

Figure 11.1: Best Unbiased Estimation

Using Definition 10.6 and $𝔼\left[X^{2}\right]=\sigma^{2}$, we find that the model's information at $\mu=0$ is

$$
    ℐ _ {0}=𝔼\left[S^{2}\right]=\frac{𝔼\left[X^{2}\right]}{\sigma^{4}}=\frac{1}{\sigma^{2}} .
$$

Since $\widetilde{\mu}$ is unbiased within the model (11.2) and the latter is a regular parametric model, we can apply the Cramér-Rao Theorem (Theorem 10.6), which states that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \geq\left(n ℐ _ {0}\right)^{-1}=\sigma^{2} / n .
$$

This completes the proof.

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.1 for arbitrary finite-variance distributions): Let $𝒫 _ {2}$ denote the class of all Borel probability measures $P$ on $ℝ$ with $𝔼 _ {P}[X^{2}] \lt \infty$, let $X _ {1}, \dots, X _ {n} \stackrel{\text{i.i.d.}}{\sim} P \in 𝒫 _ {2}$ ($n \ge 1$) with $\mu _ {0} = 𝔼 _ {P}[X]$ and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits _ {P}[X]$, and let $\widetilde{\mu} : ℝ^{n} \to ℝ$ be Borel measurable with $𝔼 _ {Q^{\otimes n}}\vert\widetilde{\mu}\vert \lt \infty$ and $𝔼 _ {Q^{\otimes n}}[\widetilde{\mu}] = 𝔼 _ {Q}[X]$ for every $Q \in 𝒫 _ {2}$. If $\sigma^{2} = 0$ (where (11.2) divides by zero) or $𝔼 _ {P^{\otimes n}}[\widetilde{\mu}^{2}] = \infty$, then $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] \ge n^{-1}\sigma^{2}$ holds trivially in $[0, \infty]$. Now assume $\sigma^{2} \gt 0$ and $𝔼 _ {P^{\otimes n}}[\widetilde{\mu}^{2}] \lt \infty$ (implementing footnotes 1-2; cf. Halmos (1946, Theorem 1) for finite-sample UMVUE theory and van der Vaart (1998, Example 25.24) and van der Vaart (1998, Theorem 25.21) for the bounded Radon-Nikodym tilting submodel in semiparametric efficiency). For $M \gt 0$, define the bounded zero-mean score $Y _ {M}(x) := W _ {M}(x) - c _ {M}$ where $W _ {M}(x) := (x - \mu _ {0})\mathbb{1}\lbrace\vert x - \mu _ {0}\vert \le M\rbrace$ and $c _ {M} := 𝔼 _ {P}[W _ {M}(X)]$. Since $\vert Y _ {M}(x)\vert \le 2M$ everywhere and $𝔼 _ {P}[Y _ {M}(X)] = 0$, for every $\vert\theta\vert \lt (2M)^{-1}$ the Radon-Nikodym tilt $dP _ {\theta}/dP(x) := 1 + \theta Y _ {M}(x) \in (0, 2)$ defines a probability measure $P _ {\theta} \in 𝒫 _ {2}$ (as $\int x^{2}\thinspace dP _ {\theta} \le 2\int x^{2}\thinspace dP \lt \infty$) with mean $𝔼 _ {P _ {\theta}}[X] = \mu _ {0} + \theta\thinspace 𝔼 _ {P}[(X - \mu _ {0})Y _ {M}(X)] = \mu _ {0} + \theta u _ {M}$, where $u _ {M} := 𝔼 _ {P}[W _ {M}(X)^{2}]$ (since $𝔼 _ {P}[X - \mu _ {0}] = 0$). Under $P _ {\theta}^{\otimes n}$, $dP _ {\theta}^{\otimes n}/dP^{\otimes n}(x _ {1}, \dots, x _ {n}) = \prod _ {i=1}^{n}(1 + \theta Y _ {M}(x _ {i})) = 1 + \theta\sum _ {i=1}^{n}Y _ {M}(x _ {i}) + \sum _ {k=2}^{n}\theta^{k}e _ {k}(x _ {1}, \dots, x _ {n})$ is an exact $\text{degree-}n$ polynomial in $\theta$ with bounded coefficients $\vert e _ {k}\vert \le \binom{n}{k}(2M)^{k}$. Because $𝔼 _ {P^{\otimes n}}\vert\widetilde{\mu}\vert \lt \infty$, finite-sum linearity of expectation gives $\mu _ {0} + \theta u _ {M} = 𝔼 _ {P _ {\theta}^{\otimes n}}[\widetilde{\mu}] = \mu _ {0} + \theta\thinspace 𝔼 _ {P^{\otimes n}}[(\widetilde{\mu} - \mu _ {0})\sum _ {i=1}^{n}Y _ {M}(X _ {i})] + \sum _ {k=2}^{n}\theta^{k}𝔼 _ {P^{\otimes n}}[\widetilde{\mu}e _ {k}]$ for all $\vert\theta\vert \lt (2M)^{-1}$ without needing extra differentiability assumptions on $\widetilde{\mu}$. Differentiating this polynomial identity at $\theta = 0$ yields $u _ {M} = 𝔼 _ {P^{\otimes n}}[(\widetilde{\mu} - \mu _ {0})\sum _ {i=1}^{n}Y _ {M}(X _ {i})]$. By Monotone Convergence (Theorem A.25), $u _ {M} \uparrow \sigma^{2} \gt 0$ as $M \to \infty$, so $u _ {M} \gt 0$ for all sufficiently large $M$; applying Cauchy-Schwarz (Theorem 4.11) and i.i.d. variance additivity with $\mathop{\mathrm{var}}\nolimits _ {P}[Y _ {M}(X)] = u _ {M} - c _ {M}^{2} \le u _ {M}$ gives $u _ {M}^{2} \le \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}]\cdot n(u _ {M} - c _ {M}^{2}) \le \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}]\cdot n u _ {M}$, whence $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] \ge u _ {M}/n \uparrow \sigma^{2}/n$ as $M \to \infty$.

**Note.** Section 11.6 gives a running proof under the simplifying assumptions of a density and bounded support. The two footnotes attached to those assumptions describe the extensions to general distributions. Here μ is the expectation, σ² is the variance, and n is the sample size (Section 11.6). Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 424-424; proof lines 436-438, 1225-1227, 440-466, 468-488; manuscript p. 231.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1162-L1174). Also: [`theorem_11_1_evariance`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1176-L1193)

---

### Theorem 11.2

**Depends on:** Definition (11.2 multivariate sample mean), Theorem 11.1

**Regime.** i.i.d. observations with finite second moment and unbiasedness over all finite-variance distributions.

**Delivers.** Minimum variance of the sample mean among all unbiased estimators of the population mean.

**Statement.**
**Theorem 11.2** Assume $𝔼\left[X^{2}\right]\lt\infty$. The sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i}$ has the lowest variance among all unbiased estimators of $\mu$.

**Proof.**
Recall that the sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i}$ is unbiased and has variance $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]=\sigma^{2} / n$. Combined with Theorem 11.1 we deduce that no unbiased estimator (including both linear and nonlinear estimators) can have a lower variance than the sample mean.

**Note (addendum).** Mathematical completion: Inheriting the hypothesis of Theorem 11.1, $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. from $P \in 𝒫 _ {2} = \lbrace Q : 𝔼 _ {Q}[X^{2}] \lt \infty\rbrace$, and "all unbiased estimators of $\mu$" means the nonparametric class $𝒰 _ {2}$ of Borel-measurable estimators $\widetilde{\mu}(X _ {1}, \dots, X _ {n})$ satisfying $𝔼 _ {Q^{\otimes n}}[\widetilde{\mu}] = 𝔼 _ {Q}[X]$ for every $Q \in 𝒫 _ {2}$ (unlike the Gauss-Markov BLUE restriction to linear combinations in Theorem 6.6). Without requiring unbiasedness over all of $𝒫 _ {2}$, the literal claim fails: at a single distribution $P$ with mean $\mu _ {0}$ and $\sigma^{2} \gt 0$, the constant $\widetilde{\mu} \equiv \mu _ {0}$ is unbiased at $P$ with variance $0 \lt \sigma^{2}/n$, and even over the parametric location family $\mathop{\mathrm{Uniform}}\nolimits([\mu - 1, \mu + 1])$ ($\mu \in ℝ$), the midrange $\frac{1}{2}(X _ {(1)} + X _ {(n)})$ is unbiased for all $\mu$ with variance $\frac{2}{(n+1)(n+2)} \lt \frac{1}{3n} = \frac{\sigma^{2}}{n}$ for every $n \ge 3$. Furthermore, $\widehat{\mu} = \bar{X} _ {n}$ is $P^{\otimes n}$-almost surely the *unique* minimum-variance estimator in $𝒰 _ {2}$ (cf. Halmos (1946, Theorem 1)): if $\widetilde{\mu} \in 𝒰 _ {2}$ achieves $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] = \sigma^{2}/n$ at $P \in 𝒫 _ {2}$, then for every $t \in ℝ$ the affine combination $\bar{X} _ {n} + t(\widetilde{\mu} - \bar{X} _ {n}) \in 𝒰 _ {2}$ satisfies Theorem 11.1 at $P$, giving $\frac{\sigma^{2}}{n} + 2t\mathop{\mathrm{cov}}\nolimits _ {P}(\bar{X} _ {n}, \widetilde{\mu} - \bar{X} _ {n}) + t^{2}\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu} - \bar{X} _ {n}] \ge \frac{\sigma^{2}}{n}$ for all $t \in ℝ$, which forces $\mathop{\mathrm{cov}}\nolimits _ {P}(\bar{X} _ {n}, \widetilde{\mu} - \bar{X} _ {n}) = 0$, whence $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu} - \bar{X} _ {n}] = \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] - \mathop{\mathrm{var}}\nolimits _ {P}[\bar{X} _ {n}] = 0$ and $\widetilde{\mu} = \bar{X} _ {n}$ $P^{\otimes n}$-almost surely.

**Note.** The paragraph immediately preceding the theorem combines the sample mean’s variance with the bound in Theorem 11.1. Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 430-430; proof lines 428-428; manuscript p. 231.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1200-L1248)

---

### Procedure (11.7 parametric method of moments)

**Depends on:** Definition (11.3 sample raw moment)

**Statement.**
Let $f(x \mid \beta)$ be a parametric density with parameter vector $\beta \in ℝ^{m}$. The moments of the model are

$$
    \mu _ {k}(\beta)=\int x^{k} f(x \mid \beta) d x.
$$

These are mappings from the parameter space to $ℝ$.

Estimate the first $m$ moments from the data, thus

$$
    \widehat{\mu} _ {k}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{k},
$$

$k=1, \ldots, m$. Take the $m$ moment equations

$$
    \begin{gathered}
    \mu _ {1}(\beta)=\widehat{\mu} _ {1} \cr
    \vdots \cr
    \mu _ {m}(\beta)=\widehat{\mu} _ {m} .
    \end{gathered}
$$

These are $m$ equations and $m$ unknowns. Solve for the solution $\widehat{\beta}$. This is the method of moments estimator of $\beta$. In some cases the solution can be found algebraically. In other cases the solution must be found numerically.

In some cases moments other than the first $m$ integer moments may be selected. For example, if the density is symmetric then there is no information in odd moments above 1, so only even moments above 1 should be used.

**Note (addendum).** Mathematical completion: Well-posedness over a parameter space $B \subseteq ℝ^{m}$ requires $𝔼 _ {\beta}\vert X\vert^{m} \lt \infty$ (or $𝔼 _ {\beta}\Vert g(X)\Vert \lt \infty$ for a general Borel-measurable $m \times 1$ moment vector $g(X)$, writing $\mu(\beta) = \int g(x)\thinspace dP _ {\beta}(x)$ so discrete and continuous models are treated uniformly) for all $\beta \in B$ (cf. `hansen_2022_econometrics :: Definition (13.3 method of moments estimator)`). Having $m$ equations in $m$ unknowns does not by itself guarantee existence or uniqueness (`hansen_2022_econometrics :: Definition (13.2 identification of moment equations)`): global uniqueness of the population parameter requires the moment map $\mu : B \to \mu(B) \subseteq ℝ^{m}$ to be injective, and in finite samples $\widehat{\mu}$ may fall outside the image $\mu(B)$ with positive probability so no exact root $\widehat{\beta} \in B$ exists (as in `Exercise 11.5` when sample variance does not exceed sample mean); solvability in $B$ holds with probability tending to ${1}$ whenever $\widehat{\mu} \xrightarrow{p} \mu(\beta _ {0})$ and $\mu(\beta _ {0}) \in \mathop{\mathrm{int}}\nolimits(\mu(B))$.

**Note.** Section 11.7 Parametric Models. Source passage: Ch_11/Ch_11.md, lines 496-522; manuscript p. 233-234.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (11.7 parametric moment estimator limit)

**Depends on:** Procedure (11.7 parametric method of moments), Result (11.4 smooth function inference), Theorem 8.9

**Regime.** i.i.d. observations, finite second moments of the chosen moment vector and a continuously differentiable parameter map at the true moments, inherited: Theorem 8.9.

**Delivers.** Normal limit and covariance matrix for the parametric method-of-moments estimator.

**Statement.**
The method of moments estimator can be written as a function of the sample moments, thus $\widehat{\beta}=$ $h(\widehat{\mu})$. Therefore the asymptotic distribution is found by Theorem 8.9.

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 _ {\mu} 𝑯$. Here, $𝑽 _ {\mu}$ is the covariance matrix for the moments used and $𝑯$ is the derivative of $𝒉(\mu)$.

**Proof.** Not proved in source. The book says: “Therefore the asymptotic distribution is found by Theorem 8.9.”

**Note (addendum).** Mathematical completion (omitted proof of parametric moment estimator consistency and asymptotic normality): Let $X _ {1}, \dots, X _ {n}$ be i.i.d. under $\beta _ {0} \in B \subseteq ℝ^{m}$, and let $g(X) \in ℝ^{m}$ be the chosen Borel-measurable moment vector with $\mu(\beta) = 𝔼 _ {\beta}[g(X)]$ and $\widehat{\mu} = \frac{1}{n}\sum _ {i=1}^{n}g(X _ {i})$. (1) *Consistency*: Assume $𝔼 _ {\beta _ {0}}\Vert g(X)\Vert \lt \infty$, $\mu : B \to \mu(B)$ is injective (global identification; Newey and McFadden (1994, Lemma 2.3)), $ℙ[\widehat{\mu} \in \mu(B)] \to 1$, and the inverse $h = \mu^{-1} : \mu(B) \to B$ is continuous at $\mu _ {0} := \mu(\beta _ {0})$ (if $\mu$ is continuous and $B$ is compact, $h$ is automatically continuous since a continuous bijection from a compact space to a Hausdorff space is a homeomorphism; on non-compact $B$, continuity of $\mu^{-1}$ at $\mu _ {0}$—equivalently well-separability $\inf _ {\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon}\Vert\mu(\beta) - \mu _ {0}\Vert \gt 0$ for all ${\epsilon \gt 0}$—must be assumed). Then $\widehat{\mu} \xrightarrow{p} \mu _ {0}$ by Theorem 7.6 and $\widehat{\beta} = h(\widehat{\mu}) \xrightarrow{p} \beta _ {0}$ by Theorem 7.7. (2) *Asymptotic normality*: Assume further that $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$, $𝔼 _ {\beta _ {0}}\Vert g(X)\Vert^{2} \lt \infty$ with $𝑽 _ {\mu} = \mathop{\mathrm{var}}\nolimits _ {\beta _ {0}}[g(X)]$, and $\mu$ is continuously differentiable near $\beta _ {0}$ with nonsingular $m \times m$ transposed Jacobian $𝑮 := \frac{\partial}{\partial \beta}\mu(\beta _ {0})^{\prime}$ ($\det 𝑮 \ne 0$). By the Inverse Function Theorem of Rudin (1976, Theorem 9.24), $\mu$ restricts to a $C^{1}$-diffeomorphism from an open neighborhood $U \subseteq \mathop{\mathrm{int}}\nolimits(B)$ of $\beta _ {0}$ onto an open neighborhood $W \subseteq ℝ^{m}$ of $\mu _ {0}$, with local $C^{1}$ inverse $h _ {\mathrm{loc}} : W \to U$ satisfying $𝑯 = \frac{\partial}{\partial u}h _ {\mathrm{loc}}(\mu _ {0})^{\prime} = 𝑮^{-1}$. Because $\widehat{\mu} \xrightarrow{p} \mu _ {0} \in W$ and $\widehat{\beta} \xrightarrow{p} \beta _ {0} \in U$, $ℙ[\widehat{\mu} \in W,\thinspace \widehat{\beta} = h _ {\mathrm{loc}}(\widehat{\mu})] \to 1$, so `Result (11.4 smooth function inference)` and Theorem 8.9 (matching Newey and McFadden (1994, Theorem 3.2), Newey and McFadden (1994, Theorem 3.4), and `hansen_2022_econometrics :: Theorem 6.10`) yield $\sqrt{n}(\widehat{\beta} - \beta _ {0}) = \sqrt{n}(h _ {\mathrm{loc}}(\widehat{\mu}) - h _ {\mathrm{loc}}(\mu _ {0})) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑯^{\prime}𝑽 _ {\mu}𝑯) = \mathrm{N}(0, 𝑮^{-1\prime}𝑽 _ {\mu}𝑮^{-1})$. (3) *Efficiency relative to MLE*: In a regular parametric model with Fisher information $ℐ(\beta _ {0}) = 𝔼 _ {\beta _ {0}}[ss^{\prime}] \gt 0$ ($s = \nabla _ {\beta}\log f(X \mid \beta _ {0}){}$), differentiating $\int (g(x) - \mu(\beta))f(x \mid \beta)\thinspace dx = 0$ gives $𝑮 = 𝔼 _ {\beta _ {0}}[s(g(X) - \mu _ {0})^{\prime}]$ and hence $𝑽 _ {\beta} - ℐ(\beta _ {0})^{-1} = 𝑮^{-1\prime}𝔼 _ {\beta _ {0}}[UU^{\prime}]𝑮^{-1} \ge 0$ for $U := (g(X) - \mu _ {0}) - 𝑮^{\prime}ℐ(\beta _ {0})^{-1}s$ (Newey and McFadden (1994, Theorem 5.1); cf. Theorem 10.7), with equality iff $g(X) - \mu _ {0} = 𝑮^{\prime}ℐ(\beta _ {0})^{-1}s$ a.s.

**Note.** Section 11.7 Parametric Models. Source passage: Ch_11/Ch_11.md, lines 524-530; manuscript p. 234.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L367-L404). Also: [`result_11_7_parametric_moment_estimator_limit_consistency`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L259-L335), [`result_11_7_parametric_moment_estimator_limit_consistency_compact`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L337-L365), [`result_11_7_parametric_moment_estimator_limit`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L114-L257)

---

### Definition (11.9 moment equation estimator)

**Depends on:** none

**Statement.**
This class of estimators take the following form. We have a parameter $\beta \in ℝ^{k}$ and a $k \times 1$ function $m(x, \beta)$ which is a function of the random variable and the parameter. The model states that the expectation of the function is known and is normalized so that it equals zero. Thus

$$
    𝔼[m(X, \beta)]=0 .
$$

The sample version of the moment function is

$$
    \bar{m} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} m\left(X _ {i}, \beta\right) .
$$

The method of moments estimator $\widehat{\beta}$ is the value which solves the $k$ nonlinear equations

$$
    \bar{m} _ {n}(\widehat{\beta})=0 .
$$

**Note (addendum).** Mathematical completion: Chapter 11 treats the just-identified Z-estimator setting where $\dim m(x, \beta) = \dim \beta = k$ (generalized to overidentified $\ell \ge k$ GMM minimization in `hansen_2022_econometrics :: Definition (13.2 moment equation model)`, `hansen_2022_econometrics :: Definition (13.3 method of moments estimator)`, and `hansen_2022_econometrics :: Definition 13.1`). Well-posedness over a parameter space $B \subseteq ℝ^{k}$ requires $x \mapsto m(x, \beta)$ to be Borel measurable with $𝔼\Vert m(X, \beta)\Vert \lt \infty$ for each $\beta \in B$. In finite samples, the nonlinear system $\bar{m} _ {n}(\beta) = 0$ on $B$ may admit no exact root or multiple roots; rigorously, one defines $\widehat{\beta} _ {n} \in B$ as a Borel-measurable approximate-zero estimator satisfying $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert \le \inf _ {\beta \in B}\Vert\bar{m} _ {n}(\beta)\Vert + o _ {p}(1)$ for consistency (van der Vaart (1998, Theorem 5.9)) or $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert = o _ {p}(n^{-1/2})$ for $\sqrt{n}$-normality (van der Vaart (1998, Theorem 5.21)), which coincides with any exact root in $B$ whenever $\bar{m} _ {n}(\beta) = 0$ is solvable (an event of probability tending to ${1}$ under the interior full-rank conditions of Theorem 11.4).

**Note.** Section 11.9 Moment Equations. Source passage: Ch_11/Ch_11.md, lines 668-684; manuscript p. 237.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 11.1

**Depends on:** Definition (11.9 moment equation estimator)

**Statement.**
**Definition 11.1** The moment parameter $\beta$ is **identified** in $B$ if there is a unique $\beta _ {0} \in B$ which solves the moment equations

$$
    𝔼[m(X, \beta)]=0 .
$$

**Note (addendum).** Mathematical completion: Requires $𝔼\Vert m(X, \beta)\Vert \lt \infty$ for every $\beta \in B$ so $m _ {0}(\beta) := 𝔼[m(X, \beta)]$ is well-defined on $B$, with $m _ {0}(\beta _ {0}) = 0$ and $m _ {0}(\beta) \ne 0$ for all $\beta \in B \setminus \lbrace\beta _ {0}\rbrace$ (matching Newey and McFadden (1994, Lemma 2.3) with positive-definite weight $𝑾 = 𝑰 _ {k}$ and `hansen_2022_econometrics :: Definition (13.2 identification of moment equations)`). When $B$ is compact and $m _ {0}$ is continuous on $B$ (as in Theorem 11.3), point identification automatically implies well-separability $\inf _ {\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon}\Vert m _ {0}(\beta)\Vert \gt 0$ for every ${\epsilon \gt 0}$ (when nonempty, $\lbrace\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon\rbrace$ is compact and $\Vert m _ {0}\Vert$ is continuous and nonzero on it, so it attains a positive minimum there; this well-separation is the hypothesis of van der Vaart (1998, Theorem 5.9)); if $B$ is non-compact, well-separability is strictly stronger than point identification because $\Vert m _ {0}(\beta)\Vert$ can decay to ${0}$ as $\Vert\beta\Vert \to \infty$ (e.g., $m _ {0}(\beta) = \beta/(1 + \beta^{2})$ on $B = ℝ$).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 728-732; manuscript p. 238.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 11.3

**Depends on:** Definition 11.1, Definition (11.9 moment equation estimator)

**Regime.** i.i.d., integrable envelope, almost sure continuity, compact parameter set and unique population zero.

**Delivers.** Consistency of the sample moment-equation solution for the unique population solution.

**Statement.**
**Theorem 11.3** Assume

1. $X _ {i}$ is i.i.d.
2. $\Vert m(x, \beta)\Vert \leq M(x)$ and $𝔼[M(X)]\lt\infty$.
3. $m(X, \beta)$ is continuous in $\beta$ with probability one..
4. $B$ is compact.
5. $\beta _ {0}$ is the unique solution to $𝔼[m(X, \beta)]=0$.

**Proof.**
Assumptions 1-4 imply that the moment function $\bar{m} _ {n}(\beta)$ is uniformly consistent for its expectation. This along with Assumption 5 can be used to show that the sample solution $\widehat{\beta}$ is consistent for the population solution $\beta _ {0}$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 11.3 uniform convergence and consistency): The theorem's conclusion (stated in the paragraph following the numbered list) is $\widehat{\beta} _ {n} \xrightarrow{p} \beta _ {0} \in B$ as $n \to \infty$, assuming $B \subseteq ℝ^{k}$ is nonempty compact, $x \mapsto m(x, \beta)$ and $M(x) \ge 0$ are Borel measurable, Assumption 5 holds in $B$, and $\widehat{\beta} _ {n} \in B$ is a measurable sequence satisfying $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert = o _ {p}(1)$ (for instance $\widehat{\beta} _ {n} \in \arg\min _ {\beta \in B}\Vert\bar{m} _ {n}(\beta)\Vert$, which is nonempty by Weierstrass's theorem, admits a Borel-measurable selector by Jennrich (1969, Lemma 2), and satisfies $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert \le \Vert\bar{m} _ {n}(\beta _ {0})\Vert \xrightarrow{p} 0$ by Theorem 7.6; note that Assumptions 1-5 alone do *not* guarantee an exact root $\bar{m} _ {n}(\beta) = 0$ in $B$, as shown by $B = [0, 1]$, $\beta _ {0} = 0$, $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathop{\mathrm{Rademacher}}\nolimits$, and $m(x, \beta) = \beta^{2} + x$, where $\bar{m} _ {n}(\beta) \ge \bar{X} _ {n} \gt 0$ has no root in $[0, 1]$ whenever $\bar{X} _ {n} \gt 0$). *Proof* (cf. Newey and McFadden (1994, Lemma 2.4), Newey and McFadden (1994, Theorem 2.6), van der Vaart (1998, Theorem 5.9), `hansen_2022_econometrics :: Theorem 22.1`, `hansen_2022_econometrics :: Theorem 22.2`, and `hansen_2022_econometrics :: Theorem 22.3`): (1) *Continuity of* $m _ {0}$: For $\beta _ {j} \to \beta$ in $B$, $m(X, \beta _ {j}) \to m(X, \beta)$ a.s. (Assumption 3) and $\Vert m(X, \beta _ {j})\Vert \le M(X) \in L^{1}$ (Assumption 2), so Dominated Convergence (Theorem A.26) implies $m _ {0}(\beta) := 𝔼[m(X, \beta)]$ is continuous on $B$. (2) *ULLN*: By Assumption 3 (a.s., $m(X, \cdot)$ is continuous on all of $B$) and a countable dense subset $D \subseteq B$ (which exists since $B \subseteq ℝ^{k}$ is separable), $\sup _ {\beta \in B}\Vert\bar{m} _ {n}(\beta) - m _ {0}(\beta)\Vert = \sup _ {\beta \in D}\Vert\bar{m} _ {n}(\beta) - m _ {0}(\beta)\Vert$ a.s. is measurable, and for each $\beta \in B$ and ${\delta \gt 0}$, $w _ {\delta}(X, \beta) := \sup _ {\beta^{\prime} \in B : \Vert\beta^{\prime} - \beta\Vert \lt \delta}\Vert m(X, \beta^{\prime}) - m(X, \beta)\Vert \le 2M(X)$ decreases to ${0}$ a.s. as ${\delta \downarrow 0}$. Fix ${\eta \gt 0}$; Theorem A.26 gives $\delta(\beta) \gt 0$ with $𝔼[w _ {\delta(\beta)}(X, \beta)] \lt \eta / 3$ and $\sup _ {\beta^{\prime} \in B : \Vert\beta^{\prime} - \beta\Vert \lt \delta(\beta)}\Vert m _ {0}(\beta^{\prime}) - m _ {0}(\beta)\Vert \lt \eta / 3$. Extracting a finite subcover $\lbrace B(\beta _ {\ell}, \delta(\beta _ {\ell}))\rbrace _ {\ell=1}^{L}$ of compact $B$ (Assumption 4) yields $\sup _ {\beta \in B}\Vert\bar{m} _ {n}(\beta) - m _ {0}(\beta)\Vert \le \max _ {1 \le \ell \le L}\Vert\bar{m} _ {n}(\beta _ {\ell}) - m _ {0}(\beta _ {\ell})\Vert + \max _ {1 \le \ell \le L}\vert\frac{1}{n}\sum _ {i=1}^{n}w _ {\delta(\beta _ {\ell})}(X _ {i}, \beta _ {\ell}) - 𝔼[w _ {\delta(\beta _ {\ell})}(X, \beta _ {\ell})]\vert + \frac{2\eta}{3}$, whose first two terms are $o _ {p}(1)$ by Theorem 7.4 and Theorem 7.6 under Assumption 1 (cf. Theorem 18.2 and van der Vaart (1998, Example 19.8)). (3) *Consistency*: Fix ${\epsilon \gt 0}$; if $B _ {\epsilon} := \lbrace\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon\rbrace$ is nonempty, it is compact, so continuous $\Vert m _ {0}(\cdot)\Vert$ attains $\gamma _ {\epsilon} := \min _ {\beta \in B _ {\epsilon}}\Vert m _ {0}(\beta)\Vert \gt 0$ by Assumption 5. On $\lbrace\Vert\widehat{\beta} _ {n} - \beta _ {0}\Vert \ge \epsilon\rbrace$, $\gamma _ {\epsilon} \le \Vert m _ {0}(\widehat{\beta} _ {n})\Vert \le \sup _ {\beta \in B}\Vert\bar{m} _ {n}(\beta) - m _ {0}(\beta)\Vert + \Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert = o _ {p}(1)$, whence $ℙ[\Vert\widehat{\beta} _ {n} - \beta _ {0}\Vert \ge \epsilon] \to 0$.

**Note.** The numbered theorem lists five assumptions. The following indented paragraph states consistency and gives the uniform-convergence argument in outline. The section expressly omits formal proofs. Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 736-742; proof lines 744-744; manuscript p. 238.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L524-L550). Also: [`theorem_11_3_ae_of_le_at_root`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L552-L595), [`theorem_11_3_ae`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L408-L522)

---

### Definition (11.10 moment matrices)

**Depends on:** Definition (11.9 moment equation estimator), Definition 11.1

**Statement.**
We next consider the asymptotic distribution. Define the moment matrices

$$
    \begin{aligned}
    \Omega & =\mathop{\mathrm{var}}\nolimits\left[m\left(X, \beta _ {0}\right)\right] \cr
    𝑸 & =𝔼\left[\frac{\partial}{\partial \beta} m\left(X, \beta _ {0}\right)^{\prime}\right] .
    \end{aligned}
$$

Let $𝒩$ be a neighborhood of $\beta _ {0}$.

**Note (addendum).** Mathematical completion: Under $𝔼[m(X, \beta _ {0})] = 0$, existence of $\Omega = \mathop{\mathrm{var}}\nolimits[m(X, \beta _ {0})] = 𝔼[m(X, \beta _ {0})m(X, \beta _ {0})^{\prime}] \in ℝ^{k \times k}$ requires $𝔼\Vert m(X, \beta _ {0})\Vert^{2} \lt \infty$. Writing $𝑸 = 𝔼[\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}] \in ℝ^{k \times k}$ (whose $(a, b)$ entry is $𝔼[\partial m _ {b}(X, \beta _ {0})/\partial \beta _ {a}]$) requires $\beta \mapsto m(X, \beta)$ to be differentiable at $\beta _ {0}$ almost surely with $𝔼\Vert\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}\Vert \lt \infty$; when $\Vert m(x, \beta _ {1}) - m(x, \beta _ {2})\Vert \le L(x)\Vert\beta _ {1} - \beta _ {2}\Vert$ on an open neighborhood $𝒩$ of $\beta _ {0}$ with $𝔼[L(X)] \lt \infty$, Dominated Convergence (Theorem A.26; cf. Newey and McFadden (1994, Lemma 3.6) for the subcase where $m(x, \cdot)$ is continuously differentiable on $𝒩$) bounds all difference quotients by $L(X)$ and equates $𝑸$ with the population Jacobian $\frac{\partial}{\partial \beta}𝔼[m(X, \beta)^{\prime}]\big\vert _ {\beta = \beta _ {0}}$ used in Assumption 2 of Theorem 11.4 (whereas for nonsmooth kinked moments, defining $𝑸 := \frac{\partial}{\partial \beta}𝔼[m(X, \beta)^{\prime}]\big\vert _ {\beta = \beta _ {0}}$ directly avoids sample differentiability, as in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 746-755; manuscript p. 238.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Theorem 11.4

**Depends on:** Theorem 11.3, Definition (11.9 moment equation estimator), Definition (11.10 moment matrices)

**Regime.** i.i.d., finite second moment, continuous expected derivative, locally Lipschitz moments, full rank Q and an interior parameter, inherited: Theorem 11.3.

**Delivers.** Asymptotic normality of the moment estimator with inverse-Jacobian sandwich covariance.

**Statement.**
**Theorem 11.4** Assume the conditions of Theorem 11.3 hold, plus

1. $𝔼\left[\left\Vert m\left(X, \beta _ {0}\right)\right\Vert^{2}\right]\lt\infty$.
2. $\frac{\partial}{\partial \beta} 𝔼[m(x, \beta)]$ is continuous in $\beta \in 𝒩$.
3. $m(X, \beta)$ is Lipschitz-continuous in $𝒩$.
4. $𝑸$ is full rank.
5. $\beta _ {0}$ is in the interior of $B$.

Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta}-\beta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)
$$

where $𝑽=𝑸^{-1 \prime} \Omega 𝑸^{-1}$.

**Proof.** Not proved in source.

**Note (printed slip).** Assumption 2 prints ∂/∂β 𝔼[m(x, β)] with lowercase x; read ∂/∂β 𝔼[m(X, β)], with the expectation taken over the random variable X.

**Note (addendum).** Mathematical completion (omitted proof of asymptotic normality for nonlinear moment equations): Make Assumption 3 precise as stochastic Lipschitz continuity on a convex open ball $𝒩 = B(\beta _ {0}, r _ {0}) \subseteq \mathop{\mathrm{int}}\nolimits(B)$ around $\beta _ {0}$ (Assumption 5): $\Vert m(x, \beta _ {1}) - m(x, \beta _ {2})\Vert \le L(x)\Vert\beta _ {1} - \beta _ {2}\Vert$ for all $\beta _ {1}, \beta _ {2} \in 𝒩$ with Borel-measurable $L$ satisfying $𝔼[L(X)^{2}] \lt \infty$, and let $𝑸(\beta) := \frac{\partial}{\partial \beta}m _ {0}(\beta)^{\prime} \in ℝ^{k \times k}$ ($m _ {0}(\beta) := 𝔼[m(X, \beta)]$) be continuous on $𝒩$ (Assumption 2) with $𝑸 := 𝑸(\beta _ {0})$ nonsingular ($\det 𝑸 \ne 0$, Assumption 4). (1) *Existence of an exact root w.p.a. 1*: Choose $r \in (0, r _ {0})$ so $\Vert(𝑸^{\prime})^{-1}\Vert\sup _ {\beta \in \overline{B}(\beta _ {0}, r)}\Vert 𝑸(\beta)^{\prime} - 𝑸^{\prime}\Vert \le 1/2$, and set $T _ {n}(\beta) := \beta - (𝑸^{\prime})^{-1}\bar{m} _ {n}(\beta)$ on $\overline{B}(\beta _ {0}, r)$. Since $m _ {0}(\beta) = (\int _ {0}^{1}𝑸(\beta _ {0} + t(\beta - \beta _ {0}))^{\prime}\thinspace dt)(\beta - \beta _ {0})$, for all $\beta \in \overline{B}(\beta _ {0}, r)$ we have $\Vert T _ {n}(\beta) - \beta _ {0}\Vert \le \frac{r}{2} + \Vert(𝑸^{\prime})^{-1}\Vert\sup _ {\tilde{\beta} \in B}\Vert\bar{m} _ {n}(\tilde{\beta}) - m _ {0}(\tilde{\beta})\Vert$; by `Theorem 18.2` (case (c), whose conditions are Assumptions 1-4 of `Theorem 11.3`), the second term is $\le r/2$ w.p.a. 1, so Brouwer's fixed-point theorem yields $\widehat{\beta} \in \overline{B}(\beta _ {0}, r)$ solving $\bar{m} _ {n}(\widehat{\beta}) = 0$ w.p.a. 1 (more generally assume $\sqrt{n}\thinspace\bar{m} _ {n}(\widehat{\beta}) = o _ {p}(1){}$). (2) *General* $L^{2}$*-Lipschitz proof* (van der Vaart (1998, Theorem 5.21); `hansen_2022_econometrics :: Theorem 22.4`): By Theorem 11.3, $\widehat{\beta} \xrightarrow{p} \beta _ {0}$, so $ℙ[\widehat{\beta} \in 𝒩] \to 1$. Set $\nu _ {n}(\beta) := \sqrt{n}(\bar{m} _ {n}(\beta) - m _ {0}(\beta))$. Under Assumption 1, Theorem 8.5 gives $\nu _ {n}(\beta _ {0}) = \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}m(X _ {i}, \beta _ {0}) \xrightarrow{d} \mathrm{N}(0, \Omega)$. Because $(𝔼[\sup _ {\Vert\beta - \beta _ {1}\Vert \lt \delta}\Vert m(X, \beta) - m(X, \beta _ {1})\Vert^{2}])^{1/2} \le (𝔼[L(X)^{2}])^{1/2}\delta$ on $𝒩$, Theorem 18.5 and Theorem 18.6 (van der Vaart (1998, Example 19.7)) imply stochastic equicontinuity $\nu _ {n}(\widehat{\beta}) - \nu _ {n}(\beta _ {0}) = o _ {p}(1)$. On $\lbrace\widehat{\beta} \in 𝒩\rbrace$, applying the scalar Mean Value Theorem row-by-row to $m _ {0,j}(\widehat{\beta}) - m _ {0,j}(\beta _ {0}) = \nabla m _ {0,j}(\beta _ {n,j}^{\ast})^{\prime}(\widehat{\beta} - \beta _ {0})$ ($1 \le j \le k$, $\Vert\beta _ {n,j}^{\ast} - \beta _ {0}\Vert \le \Vert\widehat{\beta} - \beta _ {0}\Vert \xrightarrow{p} 0$) stacks to $m _ {0}(\widehat{\beta}) = \widetilde{𝑸} _ {n}^{\prime}(\widehat{\beta} - \beta _ {0})$ with $\widetilde{𝑸} _ {n} \xrightarrow{p} 𝑸$ by Assumption 2 and Theorem 7.7. Substituting into $o _ {p}(1) = \sqrt{n}\thinspace\bar{m} _ {n}(\widehat{\beta}) = \sqrt{n}\thinspace m _ {0}(\widehat{\beta}) + \nu _ {n}(\beta _ {0}) + [\nu _ {n}(\widehat{\beta}) - \nu _ {n}(\beta _ {0})]$ gives $\widetilde{𝑸} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = -\nu _ {n}(\beta _ {0}) + o _ {p}(1)$; since $\det 𝑸 \ne 0$, $(\widetilde{𝑸} _ {n}^{\prime})^{-1} \xrightarrow{p} 𝑸^{-1\prime}$ w.p.a. 1 by Theorem 7.7, and Theorem 8.7 yields the asymptotically linear expansion $\sqrt{n}(\widehat{\beta} - \beta _ {0}) = -𝑸^{-1\prime}\nu _ {n}(\beta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1\prime}\Omega 𝑸^{-1})$. (3) *Smooth* $C^{1}$ *subcase without empirical processes* (Newey and McFadden (1994, Theorem 3.4); `hansen_2022_econometrics :: Proposition 13.1`): If $m(X, \cdot) \in C^{1}(𝒩)$ a.s. with $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r)}\Vert\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}\Vert] \lt \infty$, row-wise Mean Value Theorem directly on $\bar{m} _ {n}(\widehat{\beta}) = \bar{m} _ {n}(\beta _ {0}) + \widehat{𝑸} _ {n}^{\ast\prime}(\widehat{\beta} - \beta _ {0})$ and the compact-ball ULLN (`Theorem 18.2`, case (c), applied to $\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}$ on $\overline{B}(\beta _ {0}, r){}$) yield $\widehat{𝑸} _ {n}^{\ast} \xrightarrow{p} 𝑸$ and the same limit under $L^{1}$ rather than $L^{2}$ derivative dominance.

**Note.** Section 11.10 explicitly omits the formal proofs because of their similarity to the maximum-likelihood proofs. Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 757-771; manuscript p. 238-239.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L649-L1021). Also: [`theorem_11_4_expected_jacobian`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L597-L647)

---

### Definition (11.10 plug-in moment covariance estimator)

**Depends on:** Definition (11.10 moment matrices), Definition (11.9 moment equation estimator)

**Statement.**
The variance is estimated by the plug-in principle.

$$
    \begin{aligned}
    & \widehat{𝑽}=\widehat{𝑸}^{-1 '} \widehat{\Omega} \widehat{𝑸}^{-1} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} m\left(X _ {i}, \widehat{\beta}\right) m\left(X _ {i}, \widehat{\beta}\right)^{\prime} \cr
    & \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \frac{\partial}{\partial \beta} m\left(X _ {i}, \widehat{\beta}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Forming $\widehat{𝑸}$ and proving $\widehat{𝑽} \xrightarrow{p} 𝑽$ requires, in addition to Theorem 11.4 (with $𝔼[L(X)^{2}] \lt \infty$), that $\beta \mapsto m(X, \beta)$ is continuously differentiable almost surely on an open neighborhood $𝒩$ of $\beta _ {0}$ (or at least differentiable near $\beta _ {0}$ and continuous in derivative at $\beta _ {0}$ a.s.) with local envelope $\sup _ {\beta \in 𝒩}\Vert\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}\Vert \le D(X)$ satisfying $𝔼[D(X)] \lt \infty$ (cf. `hansen_2022_econometrics :: Definition (13.25 nonlinear GMM covariance matrix estimators)` and `hansen_2022_econometrics :: Definition (22.8 sandwich covariance matrix estimator)`). On a compact ball $\overline{B}(\beta _ {0}, r) \subseteq 𝒩$, $\Vert m(X, \beta)m(X, \beta)^{\prime}\Vert \le 2(\Vert m(X, \beta _ {0})\Vert^{2} + r^{2}L(X)^{2}) \in L^{1}$, so Newey and McFadden (1994, Lemma 4.3) (or the ULLN of Theorem 11.3 / Theorem 18.2) combined with $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ yields $\widehat{\Omega} \xrightarrow{p} 𝔼[m(X, \beta _ {0})m(X, \beta _ {0})^{\prime}] = \Omega$ (note that $\widehat{\Omega} \ge 0$ is always positive semidefinite and equals the centered sample covariance whenever $\bar{m} _ {n}(\widehat{\beta}) = 0$) and $\widehat{𝑸} \xrightarrow{p} 𝔼[\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}] = 𝑸$. Because $\det 𝑸 \ne 0$ and $\det(\cdot)$ is continuous, $ℙ[\det \widehat{𝑸} \ne 0] \to 1$, and Theorem 7.7 gives $\widehat{𝑽} = \widehat{𝑸}^{-1\prime}\widehat{\Omega}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1\prime}\Omega 𝑸^{-1} = 𝑽$ (Newey and McFadden (1994, Theorem 4.5)).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 775-783; manuscript p. 239.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (11.12 empirical distribution function)

**Depends on:** none

**Statement.**
Recall that the distribution function of a random variable $X$ is $F(x)=ℙ[X \leq x]=𝔼[\mathbb{1}\lbrace X \leq x\rbrace]$. Given a sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ of observations from $F$, the method of moments estimator for $F(x)$ is the fraction of observations less than or equal to $x$.

$$
    F _ {n}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq x\right\rbrace . \qquad (11.3)
$$

The function $F _ {n}(x)$ is called the **empirical distribution function** (EDF).

For any sample, the EDF is a valid distribution function. (It is non-decreasing, right-continuous, and limits to 0 and 1.) It is the discrete distribution which puts probability mass ${1} / n$ on each observation. It is a nonparametric estimator, as it uses no prior information about the distribution function $F(x)$. Note that while $F(x)$ may be either discrete or continuous, $F _ {n}(x)$ is by construction a step function.

The distribution function of a random vector $X \in ℝ^{m}$ is $F(x)=ℙ[X \leq x]=𝔼[\mathbb{1}\lbrace X \leq x\rbrace]$, where the inequality applies to all elements of the vector. The EDF for a sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is

$$
    F _ {n}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq x\right\rbrace .
$$

As for scalar variables, the multivariate EDF is a valid distribution function, and is the probability distribution which puts probability mass ${1} / n$ at each observation.

**Note (addendum).** Mathematical completion: For every sample realization $(X _ {1}, \dots, X _ {n}) \in (ℝ^{m})^{n}$, $F _ {n}(x) = P _ {n}(\prod _ {j=1}^{m}(-\infty, x _ {j}])$ is the CDF of the empirical probability measure $P _ {n} = \frac{1}{n}\sum _ {i=1}^{n}\delta _ {X _ {i}}$ (assigning mass $k/n$ to a point repeated $k$ times; cf. `Definition (18.3 empirical distribution function)`): (i) if $x \le y$ coordinatewise then $\mathbb{1}\lbrace X _ {i} \le x\rbrace \le \mathbb{1}\lbrace X _ {i} \le y\rbrace$ for each $i$, so $F _ {n}(x) \le F _ {n}(y)$; (ii) if $y^{(r)} \downarrow x$ coordinatewise then $\bigcap _ {r=1}^{\infty}\prod _ {j=1}^{m}(-\infty, y _ {j}^{(r)}] = \prod _ {j=1}^{m}(-\infty, x _ {j}]$, so $\mathbb{1}\lbrace X _ {i} \le y^{(r)}\rbrace \downarrow \mathbb{1}\lbrace X _ {i} \le x\rbrace$ and $F _ {n}(y^{(r)}) \downarrow F _ {n}(x)$ (coordinatewise right-continuity); (iii) since $\max _ {1 \le i \le n}\Vert X _ {i}\Vert _ {\infty} \lt \infty$, $F _ {n}(x) = 1$ once $\min _ {j}x _ {j} \ge \max _ {i}\Vert X _ {i}\Vert _ {\infty}$ and $F _ {n}(x) = 0$ once $\min _ {j}(x _ {j} - X _ {ij}) \lt 0$ for all $i$, with nonnegative rectangle mass $P _ {n}(\prod _ {j=1}^{m}(a _ {j}, b _ {j}]) \ge 0$. When $X _ {1}, \dots, X _ {n} \stackrel{\text{i.i.d.}}{\sim} F$, $n F _ {n}(x) \sim \mathop{\mathrm{Binomial}}\nolimits(n, F(x))$ (`Result (3.4 binomial moments)`) for each $x \in ℝ^{m}$, giving exact finite-sample unbiasedness $𝔼[F _ {n}(x)] = F(x)$ (and UMVUE optimality over all distributions by Theorem 11.2; cf. van der Vaart (1998, Example 25.24)), variance $\mathop{\mathrm{var}}\nolimits[F _ {n}(x)] = n^{-1}F(x)(1 - F(x))$, and covariance $\mathop{\mathrm{cov}}\nolimits(F _ {n}(x), F _ {n}(y)) = n^{-1}(F(x \wedge y) - F(x)F(y))$ where $(x \wedge y) _ {j} = \min(x _ {j}, y _ {j})$.

**Note.** Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 875-891; manuscript p. 241.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

[Previous part](part_01.md) · [Next part](part_03.md)
