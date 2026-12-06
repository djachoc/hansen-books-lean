[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (Section 11.11 Euler Equation)

**Depends on:** Definition (11.9 moment equation estimator), Theorem 11.4, Definition (11.10 plug-in moment covariance estimator)

**Statement.**
The following is a simplified version of a classic economic model which leads to a nonlinear moment equation.

Take a consumer who consumes $C _ {t}$ in period $t$ and $C _ {t+1}$ in period $t+1$. Their utility is

$$
    U\left(C _ {t}, C _ {t+1}\right)=u\left(C _ {t}\right)+\frac{1}{\beta} u\left(C _ {t+1}\right)
$$

for some utility function $u(c)$ and some discount factor $\beta$. The consumer has the budget constraint

$$
    C _ {t}+\frac{C _ {t+1}}{R _ {t+1}} \leq W _ {t}
$$

where $W _ {t}$ is their endowment and $R _ {t+1}=1+r _ {t+1}$ is the uncertain return on investment.

The expected utility from consumption of $C _ {t}$ in period $t$ is

$$
    U^{\ast}\left(C _ {t}\right)=𝔼\left[u\left(C _ {t}\right)+\frac{1}{\beta} u\left(\left(W _ {t}-C _ {t}\right)\left(R _ {t+1}\right)\right)\right]
$$

where we have substituted the budget constraint for the second period. The first order condition for selection of $C _ {t}$ is

$$
    0=u^{\prime}\left(C _ {t}\right)-𝔼\left[\frac{R _ {t+1}}{\beta} u^{\prime}\left(C _ {t+1}\right)\right] .
$$

Suppose that the consumer's utility function is constant relative risk aversion $u(c)=c^{1-\alpha} /(1-\alpha)$. Then $u^{\prime}(c)=c^{-\alpha}$ and the above equation is

$$
    0=C _ {t}^{-\alpha}-𝔼\left[\frac{R _ {t+1}}{\beta} C _ {t+1}^{-\alpha}\right]
$$

which can be rearranged as

$$
    𝔼\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta\right]=0
$$

since $C _ {t}$ is treated as known (as it is selected by the consumer at time $t$ ).

For simplicity suppose that $\beta$ is known. Then the equation is the expectation of a nonlinear equation of consumption growth $C _ {t+1} / C _ {t}$, the return on investment $R _ {t+1}$, and the risk aversion parameter $\alpha$.

We can put this in the method of moments framework by defining

$$
    m\left(R _ {t+1}, C _ {t+1}, C _ {t}, \alpha\right)=R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta .
$$

The population parameter satisfies

$$
    𝔼\left[m\left(R _ {t+1}, C _ {t+1}, C _ {t}, \alpha\right)\right]=0 .
$$

The sample estimator of $𝔼[m(X, \alpha)]$ is

$$
    \bar{m} _ {n}(\alpha)=\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta .
$$

The estimator $\widehat{\alpha}$ solves

$$
    \bar{m} _ {n}(\widehat{\alpha})=0 .
$$

The solution is found numerically. The function $\bar{m} _ {n}(\alpha)$ tends to be monotonic in $\alpha$ so there is a unique solution $\widehat{\alpha}$.

The asymptotic distribution of the method of moments estimator is

$$
    \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, V)
$$

$$
    V=\frac{\mathop{\mathrm{var}}\nolimits\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha}-\beta\right]}{\left(𝔼\left[R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\alpha} \log \left(\frac{C _ {t+1}}{C _ {t}}\right)\right]\right)^{2}} .
$$

The asymptotic variance can be estimated by

$$
    \widehat{V}=\frac{\frac{1}{n} \sum _ {t=1}^{n}\left(R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}}-\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}}\right)^{2}}{\left(\frac{1}{n} \sum _ {t=1}^{n} R _ {t+1}\left(\frac{C _ {t+1}}{C _ {t}}\right)^{-\widehat{\alpha}} \log \left(\frac{C _ {t+1}}{C _ {t}}\right)\right)^{2}} .
$$

**Note (addendum).** Mathematical completion: Requires $C _ {t} \gt 0$, $C _ {t+1} \gt 0$, $R _ {t+1} \gt 0$ a.s., and ${\beta \gt 0}$ (at $\alpha = 1$, CRRA utility is interpreted by its limit $u(c) = \log c$, preserving $u^{\prime}(c) = c^{-1} = c^{-\alpha}$ so $m(X, \alpha)$ is $C^{\infty}$ in $\alpha \in ℝ$; cf. Hansen and Singleton (1982) and `hansen_2022_econometrics :: Definition (13.27 conditional moment equation model)`). Deriving the Euler equation assumes an interior optimum $C _ {t} \in (0, W _ {t})$ with integrable dominance (Newey and McFadden (1994, Lemma 3.6)) to differentiate under the $\text{period-}t$ conditional expectation $𝔼 _ {t}[\cdot]$, after which the Law of Iterated Expectations (Theorem 4.13) yields the unconditional moment $𝔼[R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha} - \beta] = 0$. Regarding global monotonicity of $\bar{m} _ {n}(\alpha)$: $\bar{m} _ {n}^{\prime}(\alpha) = -\frac{1}{n}\sum _ {t=1}^{n}R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha}\log(C _ {t+1}/C _ {t})$ and $\bar{m} _ {n}^{\prime\prime}(\alpha) = \frac{1}{n}\sum _ {t=1}^{n}R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha}[\log(C _ {t+1}/C _ {t})]^{2} \ge 0$, so $\bar{m} _ {n}$ is globally strictly decreasing (with unique root on $ℝ$) if $C _ {t+1}/C _ {t} \gt 1$ for all $t$, whereas if $C _ {t+1}/C _ {t}$ takes values both ${\gt 1}$ and ${\lt 1}$ then $\lim _ {\alpha \to \pm\infty}\bar{m} _ {n}(\alpha) = +\infty$ so $\bar{m} _ {n}$ is U-shaped strictly convex rather than globally monotonic, requiring restriction to a compact interval $B$ on which $\alpha _ {0}$ is uniquely identified and $Q = -𝔼[R _ {t+1}(C _ {t+1}/C _ {t})^{-\alpha _ {0}}\log(C _ {t+1}/C _ {t})] \ne 0$ (Newey and McFadden (1994, Theorem 3.4)). Finally, Theorem 11.4 assumes i.i.d. draws $(R _ {t+1}, C _ {t+1}/C _ {t})$ (in time series, rational-expectations Euler errors form a martingale difference sequence $𝔼 _ {t}[m _ {t+1}(\alpha _ {0})] = 0$ with zero autocorrelation, so Hall and Heyde (1980, Theorem 3.2) delivers the identical asymptotic variance $V = \Omega / Q^{2}$ under stationary ergodicity), and when $\bar{m} _ {n}(\widehat{\alpha}) = 0$ the sample mean subtracted in the numerator of $\widehat{V}$ equals $\beta$, matching $\widehat{\Omega}$.

**Note.** Section 11.11 Example: Euler Equation. Source passage: Ch_11/Ch_11.md, lines 787-871; manuscript p. 239-240.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Hansen, Lars Peter and Kenneth J. Singleton (1982): “Generalized instrumental variables estimation of nonlinear rational expectations models,” *Econometrica*, 50, 1269-1286. · [DOI 10.2307/1911873](https://doi.org/10.2307/1911873) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
