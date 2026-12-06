[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.26 identification under censoring)

**Depends on:** Definition 4.23

**Statement.**
It might seem as if identification is a general property for parameters so long as we exclude degenerate cases. This is true for moments but not necessarily for more complicated parameters. As a case in point, consider censoring. Let $Y$ be a random variable with distribution $F$. Let $Y$ be censored from above, and $Y^{\ast}$ defined by the censoring rule

$$
    Y^{\ast}= \begin{cases}Y & \text { if } Y \leq \tau \cr \tau & \text { if } Y\gt\tau .\end{cases}
$$

That is, $Y^{\ast}$ is capped at the value $\tau$. The variable $Y^{\ast}$ has distribution

$$
    F^{\ast}(u)=\left\lbrace\begin{array}{cc}
    F(u) & \text { for } u \leq \tau \cr
    1 & \text { for } u \geq \tau .
    \end{array}\right.
$$

Let $\mu=𝔼[Y]$ be the parameter of interest. The difficulty is that we cannot calculate $\mu$ from $F^{\ast}$ except in the trivial case where there is no censoring $ℙ[Y \geq \tau]=0$. Thus the mean $\mu$ is not identified from the censored distribution.

A typical solution to the identification problem is to assume a parametric distribution. For example, let $ℱ$ be the set of normal distributions $Y \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. It is possible to show that the parameters ( $\mu, \sigma^{2}$ ) are identified for all $F \in ℱ$. That is, if we know that the uncensored distribution is normal, we can uniquely determine the parameters from the censored distribution. This is called **parametric identification** as identification is restricted to a parametric class of distributions. In modern econometrics this is viewed as a second-best solution as identification has been achieved only through the use of an arbitrary and unverifiable parametric assumption.

A pessimistic conclusion might be that it is impossible to identify parameters of interest from censored data without parametric assumptions. Interestingly, this pessimism is unwarranted. It turns out that we can identify the quantiles $q(\alpha)$ of $F$ for $\alpha \leq ℙ[Y \leq \tau]$. For example, if 20\% of the distribution is censored we can identify all quantiles for $\alpha \in(0,0.8)$. This is called **nonparametric identification** as the parameters are identified without restriction to a parametric class.

What we have learned from this little exercise is that in the context of censored data moments can only be parametrically identified while non-censored quantiles are nonparametrically identified. Part of the message is that a study of identification can help focus attention on what can be learned from the data distributions available.

**Note (printed slip).** The displayed CDF F*(u) writes u ≤ τ on the first branch and u ≥ τ on the second; since Y* ≤ τ always implies F*(τ) = 1, read u < τ on the first branch.

**Note (addendum).** Mathematical completion: Complementing the branch-boundary slip in $F^{\ast}(u) = F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + \mathbb{1}\lbrace u \ge \tau\rbrace$ (`Definition (2.22 censored random variable)`), all three identification claims match `hansen_2022_econometrics :: Definition (2.32 parametric identification)` and `hansen_2022_econometrics :: Definition (2.32 nonparametric identification)` with crisp proofs: (1) *Nonparametric non-identification of* $\mu = 𝔼[Y]$: Observing $F^{\ast}$ identifies $F(\tau-) = \lim _ {u \uparrow \tau} F^{\ast}(u) = ℙ[Y \lt \tau]$ and the censored mass $p _ {\tau} := 1 - F^{\ast}(\tau-) = ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau]$. If $p _ {\tau} = 0$, then $Y = Y^{\ast}$ $ℙ$-a.s. and $\mu = 𝔼[Y^{\ast}]$ is point-identified; whenever $p _ {\tau} \gt 0$ (even if a true latent $F$ placed all mass $p _ {\tau}$ right at $\tau$), concentrating mass $p _ {\tau}$ at $\tau + c$ ($c \ge 0$) via $F _ {c}(u) := F^{\ast}(u)\mathbb{1}\lbrace u \lt \tau\rbrace + F^{\ast}(\tau-)\mathbb{1}\lbrace\tau \le u \lt \tau + c\rbrace + \mathbb{1}\lbrace u \ge \tau + c\rbrace$ generates the *identical* observable $F _ {c}^{\ast} = F^{\ast}$ while varying $𝔼 _ {F _ {c}}[Y] = 𝔼[Y^{\ast}] + c p _ {\tau}$ across the entire half-line $[𝔼[Y^{\ast}], +\infty)$. (2) *Parametric identification under* $Y \sim \mathrm{N}(\mu, \sigma^{2})$: Requires ${\sigma \gt 0}$ (degenerate $\sigma = 0$ point masses at $\mu _ {1} \gt \tau$ and $\mu _ {2} \gt \tau$ both yield $F^{\ast}(u) = \mathbb{1}\lbrace u \ge \tau\rbrace$); for ${\sigma \gt 0}$, choosing any two points $u _ {1} \lt u _ {2} \lt \tau$ gives $\Phi^{-1}(F^{\ast}(u _ {j})) = (u _ {j} - \mu)/\sigma$ ($j = 1, 2$) since $\Phi : ℝ \to (0, 1)$ is strictly increasing, uniquely recovering $\sigma = \frac{u _ {2} - u _ {1}}{\Phi^{-1}(F^{\ast}(u _ {2})) - \Phi^{-1}(F^{\ast}(u _ {1}))} \gt 0$ and $\mu = u _ {1} - \sigma\Phi^{-1}(F^{\ast}(u _ {1}))$. (3) *Nonparametric quantile identification*: Under the lower quantile $q(\alpha) := \inf\lbrace u \in ℝ : F(u) \ge \alpha\rbrace$ ($\alpha \in (0, 1){}$), $q(\alpha)$ is nonparametrically identified on all distributions for $\alpha \in (0, F^{\ast}(\tau-)] = (0, ℙ[Y \lt \tau]]$ (which equals $(0, ℙ[Y \le \tau]]$ whenever $ℙ[Y = \tau] = 0$, e.g., for continuous $F$; if $ℙ[Y = \tau] \gt 0$ and $F^{\ast}(\tau-) \lt \alpha \le ℙ[Y \le \tau]$, moving the atom from $\tau$ to $\tau + 1$ preserves $F^{\ast}$ while changing $q(\alpha)$ from $\tau$ to $\tau + 1$): indeed, for every $\alpha \in (0, F^{\ast}(\tau-)]$ and $u \ge \tau$ we have $F(u) \ge F(\tau-) = F^{\ast}(\tau-) \ge \alpha$ and $F^{\ast}(u) = 1 \ge \alpha$, while $F(u) = F^{\ast}(u)$ for $u \lt \tau$, so $\lbrace u : F(u) \ge \alpha\rbrace = \lbrace u : F^{\ast}(u) \ge \alpha\rbrace$ and $q(\alpha) = \inf\lbrace u : F^{\ast}(u) \ge \alpha\rbrace$.

**Note.** Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1555-1576; manuscript p. 108-109.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
