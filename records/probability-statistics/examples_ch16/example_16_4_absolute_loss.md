[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.4 absolute loss)

**Depends on:** Definition (16.4 Bayes Risk), Definition (16.3 posterior density)

**Statement.**
As another example, for scalar $\theta$ consider absolute loss $\ell(T, \theta)=\vert T-\theta\vert$. In this case the Bayes Risk is

$$
    R(T \mid X)=\int _ {\Theta}\vert T-\theta\vert \pi(\theta \mid X) d \theta.
$$

which is minimized by

$$
    \widetilde{\theta} _ {\text {Bayes }}=\mathop{\mathrm{median}}\nolimits(\theta \mid X),
$$

the median of the posterior density. Thus the posterior median is the Bayes estimator under absolute loss.

**Note (addendum).** Mathematical completion (omitted proof of posterior median and check-loss quantile optimality): Let $\Pi(\cdot \mid X)$ be any proper posterior probability distribution on $ℝ$ (discrete, continuous, or mixed, not requiring a Lebesgue density) with finite posterior first moment $𝔼[\vert\theta\vert \mid X] \lt \infty$ (without which $\vert T - \theta\vert \ge \vert\theta\vert - \vert T\vert$ yields $R(T \mid X) = +\infty$ for all $T \in ℝ$, as under a Cauchy $t _ {1}$ posterior). More generally, fix any quantile level $\tau \in (0, 1)$ and consider the asymmetric check (pinball) loss $\ell _ {\tau}(T, \theta) = \rho _ {\tau}(\theta - T) := (\theta - T)(\tau - \mathbb{1}\lbrace\theta \lt T\rbrace)$ of companion `hansen_2022_econometrics :: Definition (24.4 check function)`, noting that $\tau = 1/2$ recovers absolute loss $\vert T - \theta\vert = 2\rho _ {1/2}(\theta - T)$. Since $0 \le \rho _ {\tau}(\theta - T) \le \max(\tau, 1 - \tau)(\vert\theta\vert + \vert T\vert) \in L^{1}(\Pi(\cdot \mid X))$, $R _ {\tau}(T \mid X) := 𝔼[\rho _ {\tau}(\theta - T) \mid X] \lt \infty$ for all $T \in ℝ$. Let $q \in ℝ$ be any posterior $\tau$-quantile (`Definition (2.9 quantiles and percentiles)`), characterized by $ℙ[\theta \le q \mid X] \ge \tau$ and $ℙ[\theta \ge q \mid X] \ge 1 - \tau$ (equivalently $ℙ[\theta \lt q \mid X] \le \tau$; for instance $q = \inf\lbrace t \in ℝ : ℙ[\theta \le t \mid X] \ge \tau\rbrace$). For any $T \gt q$, checking the three exhaustive regions $\theta \le q$, $q \lt \theta \le T$, and $\theta \gt T$ establishes the exact algebraic identity $\rho _ {\tau}(\theta - T) - \rho _ {\tau}(\theta - q) = (T - q)(\mathbb{1}\lbrace\theta \le q\rbrace - \tau) + (T - \theta)\mathbb{1}\lbrace q \lt \theta \le T\rbrace$; taking conditional expectations given $X$ (Bass (2024, Theorem 7.4)) yields $R _ {\tau}(T \mid X) - R _ {\tau}(q \mid X) = (T - q)(ℙ[\theta \le q \mid X] - \tau) + 𝔼[(T - \theta)\mathbb{1}\lbrace q \lt \theta \le T\rbrace \mid X] \ge 0$. Symmetrically, for any $T \lt q$, $\rho _ {\tau}(\theta - T) - \rho _ {\tau}(\theta - q) = (q - T)(\tau - \mathbb{1}\lbrace\theta \lt q\rbrace) + (\theta - T)\mathbb{1}\lbrace T \le \theta \lt q\rbrace$ yields $R _ {\tau}(T \mid X) - R _ {\tau}(q \mid X) = (q - T)(\tau - ℙ[\theta \lt q \mid X]) + 𝔼[(\theta - T)\mathbb{1}\lbrace T \le \theta \lt q\rbrace \mid X] \ge 0$ (companion `hansen_2022_econometrics :: Theorem 24.2`; van der Vaart (1998, Example 5.4); Koenker (2005, Section 1.3)). Thus the set of minimizers of $R _ {\tau}(T \mid X)$ is precisely the closed interval $[q^{-}(\tau \mid X), q^{+}(\tau \mid X)]$ of posterior $\tau$-quantiles (a unique singleton whenever $t \mapsto ℙ[\theta \le t \mid X]$ is strictly increasing across $\tau$, e.g. $\pi(\cdot \mid X) \gt 0$ near $q$); setting $\tau = 1/2$ and multiplying by ${2}$ proves that every posterior median minimizes $R(T \mid X) = 𝔼[\vert T - \theta\vert \mid X]$, and if $𝔼 _ {\pi}[\vert\theta\vert] \lt \infty$ under a proper prior, Fubini-Tonelli (Bass (2024, Theorem 11.3)) implies $q(\tau \mid X)$ minimizes integrated Bayes check/absolute risk $r(\pi, T)$.

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 124-136; manuscript p. 319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
