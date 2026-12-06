[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.31 overidentification restriction)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Statement.**
When $\ell\gt k$ the model is **overidentified** meaning that there are more moments than free parameters. This is a restriction and is testable. Such tests are called **overidentification tests**.

The instrumental variables model specifies $𝔼[Z e]=0$. Equivalently, since $e=Y-X^{\prime} \beta$ this is

$$
    𝔼[Z Y]-𝔼\left[Z X^{\prime}\right] \beta=0 .
$$

This is an ${\ell \times 1}$ vector of restrictions on the moment matrices $𝔼[Z Y]$ and $𝔼\left[Z X^{\prime}\right]$. Yet since $\beta$ is of dimension $k$ which is less than $\ell$ it is not certain if indeed such a $\beta$ exists.

**Note (addendum).** Mathematical completion: Geometrically, under $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, and $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ with $\ell \gt k$, the image $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX}) = \lbrace 𝑸 _ {ZX}b : b \in ℝ^{k}\rbrace$ is a proper $k$-dimensional linear subspace of $ℝ^{\ell}$ of codimension $\ell - k \ge 1$. A structural parameter $\beta \in ℝ^{k}$ satisfying $𝔼[Z(Y - X^{\prime}\beta)] = 0$ exists in the population if and only if $𝔼[ZY] \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$, equivalently $𝑴 _ {𝑸 _ {Z X}}𝔼[Z Y] = 0$ where $𝑴 _ {𝑸 _ {Z X}}$ projects onto $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})^{\perp}$ ($\dim\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})^{\perp} = \ell - k$). Crucial identification/power limitation (Newey (1985, Section 3)): an overidentification test only tests whether $𝔼[ZY] \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$, *not* whether $𝔼[Z e] = 0$! Whenever instrument invalidity is proportional to first-stage relevance—i.e., $𝔼[Ze] = 𝑸 _ {ZX}\delta$ for some $\delta \in ℝ^{k} \setminus \lbrace0\rbrace$—the pseudo-parameter $\beta^{\ast} := \beta + \delta$ satisfies $𝔼[Z(Y - X^{\prime}\beta^{\ast})] = 𝔼[Ze] - 𝑸 _ {ZX}\delta = 0$ *identically*, so *every* overidentification test has zero non-trivial power (asymptotic rejection rate equal to nominal size $\alpha$) against alternatives in $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$!

**Note.** Explains why $𝔼[ZY] - 𝔼[ZX']\beta = 0$ imposes $\ell - k$ testable overidentifying restrictions when $\ell \gt k$. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2191-2199; manuscript p. 376.

**Note (references).** (1) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)
