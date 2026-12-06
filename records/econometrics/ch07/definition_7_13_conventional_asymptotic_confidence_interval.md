[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.13 conventional asymptotic confidence interval)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.12 t-statistic), Definition (7.13 confidence interval)

**Statement.**
When $\widehat{\theta}$ is asymptotically normal with standard error $s(\widehat{\theta})$ the conventional confidence interval for $\theta$ takes the form

$$
    \widehat{C}=[\widehat{\theta}-c \times s(\widehat{\theta}), \quad \widehat{\theta}+c \times s(\widehat{\theta})] \qquad (7.35)
$$

where $c$ equals the $1-\alpha$ quantile of the distribution of $\vert Z\vert$. Using (7.34) we calculate that $c$ is equivalently the $1-\alpha / 2$ quantile of the standard normal distribution. Thus, $c$ solves

$$
    2 \Phi(c)-1=1-\alpha .
$$

This can be computed by, for example, $\mathtt{norminv}(1-\alpha / 2)$ in MATLAB. The confidence interval (7.35) is symmetric about the point estimator $\widehat{\theta}$ and its length is proportional to the standard error $s(\widehat{\theta})$.

Equivalently, (7.35) is the set of parameter values for $\theta$ such that the t-statistic $T(\theta)$ is smaller (in absolute value) than $c$, that is

$$
    \widehat{C}=\lbrace\theta:\vert T(\theta)\vert \leq c\rbrace=\left\lbrace\theta:-c \leq \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \leq c\right\rbrace .
$$

**Referenced equations:**

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For any $\alpha \in (0, 1)$, $1 - \alpha/2 \in (1/2, 1)$ and strict monotonicity of $\Phi : (0, \infty) \to (1/2, 1)$ ensure a unique positive solution $c = \Phi^{-1}(1 - \alpha/2) \gt 0$ to $2\Phi(c) - 1 = 1 - \alpha$. Note that exact set equality between the interval (7.35) and the inverted $t$-test set $\lbrace\theta \in ℝ : \vert T(\theta)\vert \le c\rbrace$ (`hansen_2022_probabilitystatistics :: Result (14.8 inversion of t-statistics)`) requires strict positivity $s(\widehat{\theta}) \gt 0$: when $s(\widehat{\theta}) \gt 0$, multiplying $-c \le (\widehat{\theta} - \theta)/s(\widehat{\theta}) \le c$ by $s(\widehat{\theta})$ yields $\widehat{\theta} - c\thinspace s(\widehat{\theta}) \le \theta \le \widehat{\theta} + c\thinspace s(\widehat{\theta})$, whereas on the zero-standard-error boundary $\lbrace s(\widehat{\theta}) = 0\rbrace$, (7.35) collapses to $\lbrace\widehat{\theta}\rbrace$ while $(\widehat{\theta} - \theta)/0$ is undefined unless written in multiplication form $\lbrace\theta \in ℝ : \vert\widehat{\theta} - \theta\vert \le c\thinspace s(\widehat{\theta})\rbrace$.

**Note.** The interval is equivalently obtained by inverting the absolute t-ratio. Φ and Z are defined immediately before (7.34). Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 939-957; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
