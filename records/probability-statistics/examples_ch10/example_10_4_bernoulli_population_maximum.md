[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.4 Bernoulli population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log density is $\log \pi(x \mid p)=x \log p+(1-x) \log (1-p)$ which has expected value

$$
    \ell(p)=𝔼[\log \pi(X \mid p)]=𝔼[X \log p+(1-X) \log (1-p)]=p _ {0} \log p+\left(1-p _ {0}\right) \log (1-p) .
$$

The first order condition for maximization is

$$
    \frac{p _ {0}}{p}-\frac{1-p _ {0}}{1-p}=0
$$

which has the unique solution $p=p _ {0}$. The second order condition is negative. Hence the true parameter $p _ {0}$ is the maximizer of $𝔼[\log \pi(X \mid p)]$.

**Note (addendum).** Mathematical completion: Solving the interior first-order condition requires $p _ {0} \in (0, 1)$, in which case $\ell''(p) = -p _ {0}/p^{2} - (1-p _ {0})/(1-p)^{2} \lt 0$ for all $p \in (0, 1)$ gives strict global concavity on $(0, 1)$ while $\ell(0) = \ell(1) = -\infty \lt \ell(p _ {0})$ rules out the endpoints of $[0, 1]$. In the degenerate boundary cases $p _ {0} = 0$ or $p _ {0} = 1$ on $\Theta = [0, 1]$ (with $0\log 0 := 0$), $\ell(p) = \log(1-p)$ or $\ell(p) = \log p$ is still uniquely maximized at $p = p _ {0}$, but by strict monotonicity at the boundary rather than a zero-derivative condition.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 192-204; manuscript p. 196.
