[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 uniform upper endpoint)

**Depends on:** Definition 10.4

**Statement.**
**Example**: $X \sim U[0, \theta]$. This is a tricky case. The density of $X$ is

$$
    f(x \mid \theta)=\frac{1}{\theta}, \quad 0 \leq x \leq \theta .
$$

The log density is

$$
    \log f(x \mid \theta)=\left\lbrace\begin{array}{cc}
    -\log (\theta) & 0 \leq x \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

Let $M _ {n}=\max _ {i \leq n} X _ {i}$. The log likelihood is

$$
    \ell _ {n}(\theta)=\left\lbrace\begin{array}{cc}
    -n \log (\theta) & M _ {n} \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

This is an unusually shaped log likelihood. It is negative infinity for $\theta\lt M _ {n}$ and finite for $\theta \geq M _ {n}$. It takes its maximum at $\theta=M _ {n}$ and is negatively sloped for $\theta\gt M _ {n}$. Thus the log-likelihood is maximized at $M _ {n}$. This means

$$
    \widehat{\theta}=\max _ {i \leq n} X _ {i} .
$$

Perhaps this is not surprising. By setting $\widehat{\theta}=\max _ {i \leq n} X _ {i}$ the density $U[0, \widehat{\theta}]$ is consistent with the observed data. Among all densities consistent with the observed data this density has the highest density. This achieves the highest likelihood and so is the MLE.

An interesting and different feature of this likelihood is that the likelihood is not differentiable at the maximum. Thus the MLE does not satisfy a first order condition. Hence the MLE cannot be found by solving first order conditions.

The log-likelihood is displayed in Figure 10.4 for $M _ {n}=0.9$. The maximum is marked as the MLE. The sample points are indicated by the X marks.

**Note (addendum).** Mathematical completion: With parameter space $\Theta = (0, \infty)$, existence of $\widehat{\theta} = M _ {n} \in (0, \infty)$ requires $X _ {i} \ge 0$ for all $i \le n$ and $M _ {n} \gt 0$, both holding with probability ${1}$ under $\mathrm{Uniform}[0, \theta _ {0}]$ ($\theta _ {0} \gt 0$), and strict decrease of $\theta \mapsto -n\log\theta$ on $[M _ {n}, \infty)$ (with $\ell _ {n}(\theta) = -\infty$ on $(0, M _ {n}){}$) certifies $M _ {n}$ as the unique global maximizer. Because the support $[0, \theta]$ moves with $\theta$ (van der Vaart (1998, Example 5.37), van der Vaart (1998, Counterexample 7.9)), this non-regular MLE converges at rate $n$ rather than $\sqrt{n}$ to a non-normal limit: since $ℙ _ {\theta _ {0}}(M _ {n} \le t) = (t/\theta _ {0})^{n}$ on $[0, \theta _ {0}]$, $𝔼 _ {\theta _ {0}}[M _ {n}] = \frac{n}{n+1}\theta _ {0}$, $\mathop{\mathrm{mse}}\nolimits[M _ {n}] = \frac{2\theta _ {0}^{2}}{(n+1)(n+2)} = O(n^{-2})$, the bias-corrected unbiased estimator $\widetilde{\theta} = \frac{n+1}{n}M _ {n}$ has $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}] = \frac{\theta _ {0}^{2}}{n(n+2)} = O(n^{-2})$ (strictly beating the formal $O(n^{-1})$ inverse-score-moment quantity $\theta _ {0}^{2}/n$), and $ℙ _ {\theta _ {0}}(n(\theta _ {0} - M _ {n}) \gt u) = (1 - \frac{u}{n\theta _ {0}})^{n} \to e^{-u/\theta _ {0}}$ ($u \ge 0$) gives $n(\theta _ {0} - \widehat{\theta}) \xrightarrow{d} \mathrm{Exponential}(\theta _ {0})$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 334-364, 369-371; manuscript p. 199-200.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
