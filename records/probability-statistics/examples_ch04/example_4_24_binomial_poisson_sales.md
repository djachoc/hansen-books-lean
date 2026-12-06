[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.24 binomial-Poisson sales)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
For example suppose we want a model for the number of sales at a retail store. A baseline model is that the store has $N$ customers who each make a binary decision to buy or not with some probability $p$. This is a binomial model for sales, $X \sim \mathop{\mathrm{binomial}}\nolimits(N, p)$. If the number of customers $N$ is unobserved we can also model it as a random variable. A simple model is $N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda)$. We examine this model below.

**Binomial-Poisson**. This is the retail sales model described above. The distribution of sales $X$ given $N$ customers is binomial and the distribution of the number of customers is Poisson.

$$
    \begin{aligned}
    & X \mid N \sim \mathop{\mathrm{binomial}}\nolimits(N, p) \cr
    & N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda) .
    \end{aligned}
$$

The marginal distribution of $X$ equals

$$
    \begin{aligned}
    ℙ[X=x] & =\sum _ {n=x}^{\infty}\binom{n}{x} p^{x}(1-p)^{n-x} \frac{e^{-\lambda} \lambda^{n}}{n!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda}}{x!} \sum _ {n=x}^{\infty} \frac{((1-p) \lambda)^{n-x}}{(n-x)!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda}}{x!} \sum _ {t=0}^{\infty} \frac{((1-p) \lambda)^{t}}{t!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda p}}{x!} .
    \end{aligned}
$$

The first equality is the sum of the binomial multiplied by the Poisson. The second line writes out the factorials and combines terms. The third line makes the change-of-variables $t=n-x$. The last line recognizes that the sum is over a Poisson density with parameter $(1-p) \lambda$. The result in the final line is the probability mass function for the Poisson $(\lambda p)$ distribution. Thus

$$
    X \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda p) .
$$

Hence the Binomial-Poisson model implies a Poisson distribution for sales!

This shows the (perhaps surprising) result that if customers arrive with a Poisson distribution and each makes a Bernoulli decision then total sales are distributed as Poisson.

**Note (addendum).** Mathematical completion: Assumes ${\lambda \gt 0}$ and $p \in [0, 1]$ (using $0^{0} := 1$ at $p \in \lbrace0, 1\rbrace$, with $\mathop{\mathrm{Poisson}}\nolimits(0) := \delta _ {0}$ at $p = 0$), and evaluates $ℙ[X = x]$ for integers $x \in \lbrace0, 1, 2, \ldots\rbrace$. Because $ℙ[X = x \mid N = n] = 0$ whenever $0 \le n \lt x$ (with $\mathop{\mathrm{binomial}}\nolimits(0, p)$ the point mass $\delta _ {0}$), the law of total probability (`Theorem 1.6`) $\sum _ {n=0}^{\infty} ℙ[X = x \mid N = n]ℙ[N = n]$ starts at $n = x$; in the final step, $\sum _ {t=0}^{\infty} \frac{((1 - p)\lambda)^{t}}{t!} = e^{(1 - p)\lambda}$ is the exponential Maclaurin series (`Definition A.16`), giving $e^{-\lambda}e^{(1 - p)\lambda} = e^{-\lambda p}$.

**Note.** Sections 3.4 and 3.6 define the component laws. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1397-1397, 1430-1458; manuscript p. 105-106.
