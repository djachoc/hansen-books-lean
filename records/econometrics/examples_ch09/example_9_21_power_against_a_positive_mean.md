[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.21 power against a positive mean)

**Depends on:** Definition (9.5 Type II error and power)

**Statement.**
The **power** of a test is the probability of rejecting $ℍ _ {0}$ when $ℍ _ {1}$ is true.

For simplicity suppose that $Y _ {i}$ is i.i.d. $\mathrm{N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known, consider the t-statistic $T(\theta)=\sqrt{n}(\bar{Y}-\theta) / \sigma$, and tests of $ℍ _ {0}: \theta=0$ against $ℍ _ {1}: \theta\gt0$. We reject $ℍ _ {0}$ if $T=T(0)\gt c$. Note that

$$
    T=T(\theta)+\sqrt{n} \theta / \sigma
$$

and $T(\theta)$ has an exact $\mathrm{N}(0,1)$ distribution. This is because $T(\theta)$ is centered at the true mean $\theta$, while the test statistic $T(0)$ is centered at the (false) hypothesized mean of 0.

The power of the test is

$$
    ℙ[T\gt c \mid \theta]=ℙ[\mathrm{Z}+\sqrt{n} \theta / \sigma\gt c]=1-\Phi(c-\sqrt{n} \theta / \sigma) .
$$

This function is monotonically increasing in $\mu$ and $n$, and decreasing in $\sigma$ and $c$.

Notice that for any $c$ and ${\theta \neq 0}$ the power increases to 1 as $n \rightarrow \infty$. This means that for $\theta \in ℍ _ {1}$ the test will reject $ℍ _ {0}$ with probability approaching 1 as the sample size gets large. We call this property **test consistency**.

**Note (printed slip).** After the power formula the text says the function is “monotonically increasing in μ and n”; no μ appears in this example and the mean is θ, so read “increasing in θ and n”.

**Note (printed slip).** The text says “for any c and θ ≠ 0 the power increases to 1 as n → ∞”; for this one-sided test (reject when T > c) that holds only for θ > 0, the alternative ℍ₁, while for θ < 0 the power 1 − Φ(c − √n θ/σ) tends to 0.

**Note (addendum).** Mathematical completion: Assuming ${\sigma \gt 0}$, for $Y _ {1}, \dots, Y _ {n} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta, \sigma^{2})$ the family has strict monotone likelihood ratio in $\bar{Y}$, so by the Neyman–Pearson Lemma (`hansen_2022_probabilitystatistics :: Theorem 13.5`, `hansen_2022_probabilitystatistics :: Result (13.11 most powerful normal mean test)`) the test $\lbrace T(0) \gt \Phi^{-1}(1 - \alpha)\rbrace$ is the **exact finite-sample uniformly most powerful (UMP)** $\text{level-}\alpha$ test of $ℍ _ {0} : \theta \le 0$ against $ℍ _ {1} : \theta \gt 0$, with partial derivatives $\frac{\partial\pi}{\partial\theta} = \frac{\sqrt{n}}{\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma}) \gt 0$ for all $\theta \in ℝ$, $\frac{\partial\pi}{\partial n} = \frac{\theta}{2\sqrt{n}\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly positive iff ${\theta \gt 0}$, strictly negative when ${\theta \lt 0}$), and $\frac{\partial\pi}{\partial\sigma} = -\frac{\sqrt{n}\theta}{\sigma^{2}}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly negative iff ${\theta \gt 0}$).

**Note.** Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 883-901; manuscript p. 245.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
