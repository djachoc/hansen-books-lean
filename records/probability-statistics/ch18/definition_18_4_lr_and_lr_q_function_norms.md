[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.4 Lr and Lr(Q) function norms)

**Depends on:** none

**Statement.**
To start we require a norm on the function space. The most common is the $L _ {r}$ norm for $r \geq 1$. For a function $h(x)$ the $L _ {r}$ **norm** is

$$
    \Vert h\Vert _ {r}=\left(𝔼\left[\Vert h(X)\Vert^{r}\right]\right)^{1 / r} .
$$

This depends on the distribution $F$ of $X$. It will be sometimes useful to make this dependence explicit. For a distribution $Q$ let $𝔼 _ {Q}[h(X)]=\int h(x) d Q(x)$, and let

$$
    \Vert h\Vert _ {Q, r}=\left(𝔼 _ {Q}\left[\Vert h(X)\Vert^{r}\right]\right)^{1 / r} .
$$

This is the $L _ {r}$ norm when the expectation is calculated with the distribution $Q$.

**Note (addendum).** Mathematical completion: Well-posedness requires $r \in [1, \infty)$, a Borel probability measure $Q$ on $𝒳$, and a Borel-measurable function $h : 𝒳 \to ℝ^{d}$ with $\Vert h\Vert _ {Q, r} \lt \infty$ (which also ensures $𝔼 _ {Q}\Vert h(X)\Vert \le \Vert h\Vert _ {Q, r} \lt \infty$ by Hölder's/Jensen's inequality (`Theorem 4.15`, `Theorem 2.9`) so $𝔼 _ {Q}[h(X)]$ exists when $h \in ℒ^{r}(Q){}$). Strictly speaking, on the space $ℒ^{r}(Q)$ of measurable functions, $\Vert\cdot\Vert _ {Q, r}$ is a seminorm rather than a norm because $\Vert h\Vert _ {Q, r} = 0$ holds if and only if $h(x) = 0$ for $Q$-almost every $x \in 𝒳$; it defines a genuine norm on the quotient Banach space $L^{r}(Q)$ of $Q$-almost-everywhere equivalence classes.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 74-86; manuscript p. 358.
