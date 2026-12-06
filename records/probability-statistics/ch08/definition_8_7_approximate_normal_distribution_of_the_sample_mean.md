[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.7 approximate normal distribution of the sample mean)

**Depends on:** none

**Statement.**
The central limit theorem says that

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \qquad (8.3)
$$

which means that the distribution of the random variable $\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is approximately the same as $\mathrm{N}\left(0, \sigma^{2}\right)$ when $n$ is large. We sometimes use the CLT, however, to approximate the distribution of the unnormalized statistic $\bar{X} _ {n}$. In this case we may write

$$
    \bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}\left(\mu, \frac{\sigma^{2}}{n}\right) . \qquad (8.4)
$$

Technically this means nothing different from (8.3). Equation (8.4) is an informal interpretive statement. Its usage, however, is to suggest that $\bar{X} _ {n}$ is approximately distributed as $\mathrm{N}\left(\mu, \sigma^{2} / n\right)$. The " $a$ " means that the left-hand-side is approximately (asymptotically upon rescaling) distributed as the right-hand-side.

**Note (addendum).** Mathematical completion: In `Definition 8.1`, the target law of $\xrightarrow{d}$ must be fixed and cannot depend on $n$ (indeed $\bar{X} _ n \xrightarrow{d} \mu$ degenerately as $n \to \infty$). When $X _ 1, \dots, X _ n$ are i.i.d. with $\sigma = (\mathop{\mathrm{var}}\nolimits[X])^{1/2} \gt 0$, the rigorous mathematical meaning of the informal notation $\bar{X} _ n \underset{a}{\sim} \mathrm{N}(\mu, \sigma^2/n)$ in (8.4) is uniform CDF approximation: because the limit CDF $\Phi(u/\sigma)$ of $\mathrm{N}(0, \sigma^2)$ is continuous everywhere on $ℝ$, Pólya's Theorem in van der Vaart (1998, Lemma 2.11) strengthens `Theorem 8.3` to $\sup _ {u \in ℝ}\vert ℙ(\sqrt{n}(\bar{X} _ n - \mu) \le u) - \Phi(u/\sigma)\vert \to 0$, and substituting $u = \sqrt{n}(x - \mu)$ yields $\sup _ {x \in ℝ}\vert ℙ(\bar{X} _ n \le x) - \Phi(\frac{x - \mu}{\sigma/\sqrt{n}})\vert \to 0$ as $n \to \infty$ (with quantitative uniform rate $O(𝔼\vert X - \mu\vert^3 / (\sigma^3\sqrt{n}))$ whenever $𝔼\vert X\vert^3 \lt \infty$ by the Berry–Esseen theorem in Davidson (1994, Theorem 25.7); see also `Theorem 9.11`).

**Note.** The subscript a denotes the chapter’s informal large-sample approximation. Theorem 8.3 gives the convergence statement used here. Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 153-165; manuscript p. 169.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
