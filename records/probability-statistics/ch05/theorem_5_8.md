[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.8

**Depends on:** Definition 5.2, Definition 5.3, Definition (5.6 standardized truncation point), Exercise 5.2

**Regime.** Univariate normal with cutoff c and standardized cutoff c*. No additional moment condition is stated.

**Delivers.** One-sided truncation probabilities, truncated first moments, conditional means and variances.

**Statement.**
**Theorem 5.8 Moments of the Truncated Normal Distribution**. If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ then for $c^{\ast}=(c-\mu) / \sigma$

1. $𝔼[\mathbb{1}\lbrace X\lt c\rbrace]=\Phi\left(c^{\ast}\right)$
2. $𝔼[\mathbb{1}\lbrace X\gt c\rbrace]=1-\Phi\left(c^{\ast}\right)$
3. $𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]=\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)$
4. $𝔼[X \mathbb{1}\lbrace X\gt c\rbrace]=\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c^{\ast}\right)$
5. $𝔼[X \mid X\lt c]=\mu-\sigma \lambda\left(c^{\ast}\right)$
6. $𝔼[X \mid X\gt c]=\mu+\sigma \lambda\left(-c^{\ast}\right)$
7. $\mathop{\mathrm{var}}\nolimits[X \mid X\lt c]=\sigma^{2}\left(1-c^{\ast} \lambda\left(c^{\ast}\right)-\lambda\left(c^{\ast}\right)^{2}\right)$
8. $\mathop{\mathrm{var}}\nolimits[X \mid X\gt c]=\sigma^{2}\left(1+c^{\ast} \lambda\left(-c^{\ast}\right)-\lambda\left(-c^{\ast}\right)^{2}\right)$.

**Proof.**
It is convenient to set $Z=(X-\mu) / \sigma$ which is standard normal with density $\phi(x)$, so that we have the decomposition $X=\mu+\sigma Z$.

For part 1 we note that $\mathbb{1}\lbrace X\lt c\rbrace=\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace$. Then

$$
    𝔼[\mathbb{1}\lbrace X\lt c\rbrace]=𝔼\left[\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\Phi\left(c^{\ast}\right) .
$$

For part 2 note that $\mathbb{1}\lbrace X\gt c\rbrace=1-\mathbb{1}\lbrace X \leq c\rbrace$. Then

$$
    𝔼[\mathbb{1}\lbrace X\gt c\rbrace]=1-𝔼[\mathbb{1}\lbrace X \leq c\rbrace]=1-\Phi\left(c^{\ast}\right) .
$$

For part 3 we use the fact that $\phi^{\prime}(x)=-x \phi(x)$. (See Exercise 5.2.) Then

$$
    𝔼\left[Z \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\int _ {-\infty}^{c^{\ast}} z \phi(z) d z=-\int _ {-\infty}^{c^{\ast}} \phi^{\prime}(z) d z=-\phi\left(c^{\ast}\right) .
$$

Using this result, $X=\mu+\sigma Z$, and part 1

$$
    \begin{aligned}
    𝔼[X \mathbb{1}\lbrace X\lt c\rbrace] & =\mu 𝔼\left[\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]+\sigma 𝔼\left[Z \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right] \cr
    & =\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated.

For part 4 we use part 3 and the fact that $𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \geq c\rbrace]=\mu$ to deduce that

$$
    \begin{aligned}
    𝔼[X \mathbb{1}\lbrace X\gt c\rbrace] & =\mu-\left(\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)\right) \cr
    & =\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c _ {\ast}\right) .
    \end{aligned}
$$

For part 5 note

$$
    ℙ[X\lt c]=ℙ\left[Z\lt c^{\ast}\right]=\Phi\left(c^{\ast}\right) .
$$

Then apply part 3 to find

$$
    𝔼[X \mid X\lt c]=\frac{𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]}{ℙ[X\lt c]}=\mu-\sigma \frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}=\mu-\sigma \lambda\left(c^{\ast}\right)
$$

as stated.

For part 6, we have the similar calculation

$$
    𝔼[X \mid X\gt c]=\frac{𝔼[X \mathbb{1}\lbrace X\gt c\rbrace]}{ℙ[X\gt c]}=\mu+\sigma \frac{\phi\left(c^{\ast}\right)}{1-\Phi\left(c^{\ast}\right)}=\mu+\sigma \lambda\left(-c^{\ast}\right) .
$$

For part 7 first observe that if we replace $c$ with $c^{\ast}$ the answer will be invariant to $\mu$ and proportional to $\sigma^{2}$. Thus without loss of generality we make the calculation for $Z \sim \mathrm{\nobreakspace N}(0,1)$ instead of $X$. Using $\phi^{\prime}(x)=-x \phi(x)$ and integration by parts we find

$$
    𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\int _ {-\infty}^{c^{\ast}} x^{2} \phi(x) d x=-\int _ {-\infty}^{c^{\ast}} x \phi^{\prime}(x) d x=\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right) . \qquad (5.1)
$$

The truncated variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[Z \mid Z\lt c^{\ast}\right] & =\frac{𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]}{ℙ\left[Z\lt c^{\ast}\right]}-\left(𝔼\left[Z \mid Z\lt c^{\ast}\right]\right)^{2} \cr
    & =1-c^{\ast} \frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}-\left(\frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}\right)^{2} \cr
    & =1-c^{\ast} \lambda\left(c^{\ast}\right)-\lambda\left(c^{\ast}\right)^{2} .
    \end{aligned}
$$

Scaled by $\sigma^{2}$ this is the stated result. Part 8 follows by a similar calculation.

**Note (printed slip).** In the proof of part 4 the last line of the display prints $\sigma\phi(c _ {\ast})$, with the star as a subscript. Read $\sigma\phi(c^{\ast})$, with the standardized truncation point $c^{\ast}$ of the statement.

**Note (addendum).** The paragraph after the theorem says that truncation reduces the variance “so long as truncation affects less than half of the original distribution” and that “the variance increases at sufficiently high truncation levels”. Parts 7 and 8 say otherwise. By part 7 of Theorem 5.7 they are $\mathop{\mathrm{var}}\nolimits[X \mid X\lt c]=\sigma^{2}\left(1+\lambda^{\prime}(c^{\ast})\right)$ and $\mathop{\mathrm{var}}\nolimits[X \mid X\gt c]=\sigma^{2}\left(1+\lambda^{\prime}(-c^{\ast})\right)$ with $-1\lt\lambda^{\prime}\lt0$, so the truncated variance lies strictly between ${0}$ and $\sigma^{2}$ for every finite $c$; and since $\lambda$ is convex (part 8 of Theorem 5.7) it becomes smaller, not larger, as more of the distribution is cut off.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ ($c, \mu \in ℝ$) so that $c^{\ast} = (c - \mu)/\sigma$ and $Z = (X - \mu)/\sigma \sim \mathrm{N}(0, 1)$ are well-defined and the conditioning events have strictly positive probability $ℙ(X \lt c) = \Phi(c^{\ast}) \gt 0$ and $ℙ(X \gt c) = 1 - \Phi(c^{\ast}) \gt 0$ for every $c \in ℝ$ (in the second line of the part 4 proof display, $\sigma\phi(c _ {\ast})$ is a typo for $\sigma\phi(c^{\ast}){}$). Continuity of the normal law gives $ℙ(X = c) = 0$, justifying replacing $\le$ and $\ge$ with $\lt$ and $\gt$ in parts 2 and 4; in parts 3 and 7, evaluating the improper integrals via `Theorem A.20` and `Theorem A.21` uses $\lim _ {\vert z\vert \to \infty}\phi(z) = 0$ and $\lim _ {\vert x\vert \to \infty}x\phi(x) = 0$, together with affine scaling $\mathop{\mathrm{var}}\nolimits[\mu + \sigma Z \mid Z \lt c^{\ast}] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[Z \mid Z \lt c^{\ast}]$ under the conditional probability measure $ℙ(\cdot \mid Z \lt c^{\ast})$. For the omitted proof of part 8, set $\widetilde{Z} = -Z \sim \mathrm{N}(0, 1)$ (`Result (5.2 standard normal symmetry)`), so $\lbrace X \gt c\rbrace = \lbrace\widetilde{Z} \lt -c^{\ast}\rbrace$ and $X = \mu - \sigma\widetilde{Z}$; applying part 7 to $\widetilde{Z}$ at cutoff $-c^{\ast}$ yields $\mathop{\mathrm{var}}\nolimits[X \mid X \gt c] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[\widetilde{Z} \mid \widetilde{Z} \lt -c^{\ast}] = \sigma^{2}(1 - (-c^{\ast})\lambda(-c^{\ast}) - \lambda(-c^{\ast})^{2}) = \sigma^{2}(1 + c^{\ast}\lambda(-c^{\ast}) - \lambda(-c^{\ast})^{2})$. Crucially, by parts 7–8 of `Theorem 5.7` (Sampford (1953)), $1 - c^{\ast}\lambda(c^{\ast}) - \lambda(c^{\ast})^{2} = 1 + \lambda'(c^{\ast}) \in (0, 1)$ and $\frac{d}{dc^{\ast}}\mathop{\mathrm{var}}\nolimits[X \mid X \lt c] = \sigma^{2}\lambda''(c^{\ast}) \gt 0$ for all $c^{\ast} \in ℝ$, so truncation **strictly reduces variance** ($0 \lt \mathop{\mathrm{var}}\nolimits[X \mid X \lt c] \lt \sigma^{2}$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X \mid X \gt c] \lt \sigma^{2}$) at *every* finite cutoff $c \in ℝ$, with $\mathop{\mathrm{var}}\nolimits[X \mid X \lt c] \downarrow 0$ as $c^{\ast} \to -\infty$ and $\mathop{\mathrm{var}}\nolimits[X \mid X \gt c] \downarrow 0$ as $c^{\ast} \to +\infty$ (correcting the post-theorem commentary; parts 4, 6, and 8 directly underpin the Tobit and Heckman selection formulas in `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`, `hansen_2022_econometrics :: Result (27.9 sample selection CEF under normal selection error)`, and `hansen_2022_econometrics :: Result (27.10 selected sample CEF in Heckman model)`).

**Note.** The proof uses the density derivative from Exercise 5.2, which is marked UNVERIFIED. Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 156-165; proof lines 382-458; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L934-L1114)
