[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.32 top-coded income)

**Depends on:** Definition 2.10

**Statement.**
As a case in point, consider the context of censoring. Let $Y$ be a random variable with distribution $F$. Instead of observing $Y$, we observe $Y^{\ast}$ defined by the censoring rule

$$
    Y^{\ast}=\left\lbrace\begin{array}{lr}
    Y & \text { if } Y \leq \tau \cr
    \tau & \text { if } Y\gt\tau .
    \end{array}\right.
$$

That is, $Y^{\ast}$ is capped at the value $\tau$. A common example is income surveys, where income responses are "top-coded" meaning that incomes above the top code $\tau$ are recorded as the top code. The observed variable $Y^{\ast}$ has distribution

$$
    F^{\ast}(u)=\left\lbrace\begin{array}{cc}
    F(u) & \text { for } u \leq \tau \cr
    1 & \text { for } u \geq \tau .
    \end{array}\right.
$$

We are interested in features of the distribution $F$ not the censored distribution $F^{\ast}$. For example, we are interested in the expected wage $\mu=𝔼[Y]$. The difficulty is that we cannot calculate $\mu$ from $F^{\ast}$ except in the trivial case where there is no censoring $ℙ[Y \geq \tau]=0$. Thus the expectation $\mu$ is not generically identified from the censored distribution.

**Note (printed slip).** The display for the censored distribution prints F*(u) = F(u) for u ≤ τ and F*(u) = 1 for u ≥ τ, so both branches cover u = τ. Because Y* never exceeds τ, F*(τ) = 1: read the first branch as u < τ.

**Note (addendum).** Mathematical completion (exact boundary condition $ℙ[Y \gt \tau] = 0$ and constructive proof of non-identification): Complementing the printed-slip note on $F^{\ast}(u) = F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + \mathbb{1}\lbrace u \ge \tau\rbrace$ for $Y^{\ast} = \min(Y, \tau)$, refine the boundary condition printed as $\text{"}ℙ[Y \ge \tau] = 0$": if $ℙ[Y \gt \tau] = 0$ (i.e., $F(\tau) = 1$, even when $ℙ[Y = \tau] \gt 0$, such as $Y \equiv \tau$), then $Y^{\ast} = \min(Y, \tau) = Y$ $ℙ$-almost surely, so $F^{\ast} = F$ everywhere and $\mu = 𝔼[Y^{\ast}]$ *is* identified (though observe from $F^{\ast}$ alone one knows only $ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau]$, so *certifying* $ℙ[Y \gt \tau] = 0$ from $F^{\ast}$ alone without prior support knowledge indeed requires $ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau] = 0$!). Constructive proof of non-identification whenever $p _ {+} := ℙ[Y \gt \tau] = 1 - F(\tau) \gt 0$ (assuming $𝔼\vert Y\vert \lt \infty$): for every $c \gt \tau$, define $\tilde{F} _ {c}(u) := F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + F(\tau)\mathbb{1}\lbrace\tau \le u \lt c\rbrace + \mathbb{1}\lbrace u \ge c\rbrace$, placing the censored upper mass $p _ {+}$ at $c$. Every $\tilde{F} _ {c}$ belongs to $\lbrace G : \int \vert y\vert\thinspace dG(y) \lt \infty\rbrace$ and generates the *identical* observable censored distribution $\tilde{F} _ {c}^{\ast} = F^{\ast}$, yet $𝔼 _ {\tilde{F} _ {c}}[Y] = 𝔼[Y\mathbb{1}\lbrace Y \le \tau\rbrace] + p _ {+}c$ spans the entire open half-line $(𝔼[Y^{\ast}], +\infty)$ as $c$ ranges over $(\tau, \infty)$ (Manski (2003, Chapter 1)).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1870-1888; manuscript p. 55-56.

**Note (references).** (1) Manski, Charles F. (2003): *Partial Identification of Probability Distributions*, Springer. · [DOI 10.1007/b97478](https://doi.org/10.1007/b97478)
