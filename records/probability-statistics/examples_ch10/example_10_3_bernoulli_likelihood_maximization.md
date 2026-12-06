[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.3 Bernoulli likelihood maximization)

**Depends on:** Example (10.3 Bernoulli log likelihood), Theorem 10.1

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The first order condition is

$$
    0=\frac{d}{d p} \ell _ {n}(p)=\frac{n \bar{X} _ {n}}{p}-\frac{n\left(1-\bar{X} _ {n}\right)}{1-p} .
$$

The unique solution is $\widehat{p}=\bar{X} _ {n}$. The second order condition is

$$
    \frac{d^{2}}{d p^{2}} \ell _ {n}(\widehat{p})=-\frac{n \bar{X} _ {n}}{\widehat{p}^{2}}-\frac{n\left(1-\bar{X} _ {n}\right)}{(1-\widehat{p})^{2}}=-\frac{n}{\widehat{p}(1-\widehat{p})}\lt0 .
$$

Thus $\widehat{p}$ is the maximizer.

**Note (addendum).** Mathematical completion: The displayed first- and second-order conditions require an interior sample mean $\bar{X} _ {n} \in (0, 1)$, on which $\frac{d^{2}}{dp^{2}}\ell _ {n}(p) = -\frac{n\bar{X} _ {n}}{p^{2}} - \frac{n(1-\bar{X} _ {n})}{(1-p)^{2}} \lt 0$ for all $p \in (0, 1)$ gives strict global concavity and $\lim _ {p \downarrow 0}\ell _ {n}(p) = \lim _ {p \uparrow 1}\ell _ {n}(p) = -\infty$. However, for any $p _ {0} \in (0, 1)$ and finite $n \ge 1$, the boundary realizations $\bar{X} _ {n} = 0$ and $\bar{X} _ {n} = 1$ occur with strictly positive probability $(1 - p _ {0})^{n} + p _ {0}^{n} \gt 0$: on $\lbrace\bar{X} _ {n} \in \lbrace0, 1\rbrace\rbrace$ the displayed second derivative $-\frac{n}{\widehat{p}(1-\widehat{p})}$ divides by zero, $L _ {n}(p)$ has no maximizer on the open interval $\Theta = (0, 1)$ (an instance of complete separation, cf. `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`), and $\widehat{p} = \bar{X} _ {n} \in \lbrace0, 1\rbrace$ is the unique boundary maximizer of $L _ {n}(p) = p^{n\bar{X} _ {n}}(1-p)^{n(1-\bar{X} _ {n})}$ only when the parameter space is closed to $\Theta = [0, 1]$ (with $0^{0} := 1$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 140-152; manuscript p. 195-196.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
