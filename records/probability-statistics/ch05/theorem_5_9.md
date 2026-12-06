[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.9

**Depends on:** Definition 5.2, Definition (5.6 standardized truncation point), Definition (5.6 censoring from below), Definition (5.6 censoring from above), Theorem 5.8

**Regime.** Univariate normal censored from above or below at a fixed cutoff c. No additional moment condition is stated.

**Delivers.** Means and variances after censoring from either direction, subject to the remark on part 4.

**Statement.**
**Theorem 5.9 Moments of the Censored Normal Distribution**. If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ then for $c^{\ast}=(c-\mu) / \sigma$

1. $𝔼\left[X^{\ast}\right]=\mu+\sigma c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c^{\ast}\right)$
2. $𝔼\left[X _ {\ast}\right]=\mu+\sigma c^{\ast} \Phi\left(c^{\ast}\right)+\sigma \phi\left(c^{\ast}\right)$
3. $\mathop{\mathrm{var}}\nolimits\left[X^{\ast}\right]=\sigma^{2}\left(1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2}\right)$
4. $\mathop{\mathrm{var}}\nolimits\left[X _ {\ast}\right]=\sigma^{2}\left(1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast} \Phi\left(c^{\ast}\right)+\phi\left(c^{\ast}\right)\right)^{2}\right)$.

**Proof.**
We can write $X^{\ast}=c \mathbb{1}\lbrace X\gt c\rbrace+X \mathbb{1}\lbrace X \leq c\rbrace$. Thus

$$
    \begin{aligned}
    𝔼\left[X^{\ast}\right] & =c 𝔼[\mathbb{1}\lbrace X\gt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \leq c\rbrace] \cr
    & =c\left(1-\Phi\left(c^{\ast}\right)\right)+\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right) \cr
    & =\mu+c\left(1-\Phi\left(c^{\ast}\right)\right)-\mu\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c _ {\ast}\right) \cr
    & =\mu+\sigma c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated in part 1. Similarly $X _ {\ast}=c \mathbb{1}\lbrace X\lt c\rbrace+X \mathbb{1}\lbrace X \geq c\rbrace$. Thus

$$
    \begin{aligned}
    𝔼\left[X _ {\ast}\right] & =c 𝔼[\mathbb{1}\lbrace X\lt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \geq c\rbrace] \cr
    & =c \Phi\left(c^{\ast}\right)+\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c^{\ast}\right) \cr
    & =\mu+\sigma c^{\ast} \Phi\left(c^{\ast}\right)+\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated in part 2.

For part 3 first observe that if we replace $c$ with $c^{\ast}$ the answers will be invariant to $\mu$ and proportional to $\sigma^{2}$. Thus without loss of generality we make the calculation for $Z \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ instead of $X$. We calculate that

$$
    \begin{aligned}
    𝔼\left[Z^{\ast 2}\right] & =c^{\ast 2} 𝔼\left[\mathbb{1}\left\lbrace Z\gt c^{\ast}\right\rbrace\right]+𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z \leq c^{\ast}\right\rbrace\right] \cr
    & =c^{\ast 2}\left(1-\Phi\left(c^{\ast}\right)\right)+\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right) .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[Z^{\ast}\right] & =𝔼\left[Z^{\ast 2}\right]-\left(𝔼\left[Z^{\ast}\right]\right)^{2} \cr
    & =c^{\ast 2}\left(1-\Phi\left(c^{\ast}\right)\right)+\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2} \cr
    & =1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2}
    \end{aligned}
$$

which is part 3. Part 4 follows by a similar calculation.

**Note (printed slip).** In the derivation of $𝔼[X^{\ast}]$ the third line of the display prints $-\sigma\phi(c _ {\ast})$, with the star as a subscript. Read $-\sigma\phi(c^{\ast})$.

**Note (printed slip).** The proof of part 3 says that the calculation is made “for $Z \sim \mathrm{N}(\mu,\sigma^{2})$ instead of $X$”. Read $Z \sim \mathrm{N}(0,1)$: the display that follows uses $𝔼\left[Z^{2}\mathbb{1}\lbrace Z \leq c^{\ast}\rbrace\right]=\Phi(c^{\ast})-c^{\ast}\phi(c^{\ast})$, which holds for the standard normal, and the same step in the proof of Theorem 5.8 (part 7) prints $\mathrm{N}(0,1)$.

**Note (addendum).** Part 4 is false as printed. It reads $\mathop{\mathrm{var}}\nolimits[X _ {\ast}]=\sigma^{2}\left(1+(c^{\ast2}-1)(1-\Phi(c^{\ast}))-c^{\ast}\phi(c^{\ast})-\left(c^{\ast}\Phi(c^{\ast})+\phi(c^{\ast})\right)^{2}\right)$, which repeats the terms $(c^{\ast2}-1)(1-\Phi(c^{\ast}))-c^{\ast}\phi(c^{\ast})$ of part 3. The calculation of the proof, done for censoring from below, gives $\mathop{\mathrm{var}}\nolimits[X _ {\ast}]=\sigma^{2}\left(1+(c^{\ast2}-1)\Phi(c^{\ast})+c^{\ast}\phi(c^{\ast})-\left(c^{\ast}\Phi(c^{\ast})+\phi(c^{\ast})\right)^{2}\right)$. At $\mu=0$, $\sigma=1$, $c=1$ the printed expression is about $-0.42$, which cannot be a variance; the corrected one is about ${0.07}$. Parts 1 to 3 are correct as printed.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ ($c, \mu \in ℝ$) so $c^{\ast} = (c - \mu)/\sigma$ is well-defined and $ℙ(X = c) = 0$ (ensuring $𝔼[X\mathbb{1}\lbrace X \le c\rbrace] = 𝔼[X\mathbb{1}\lbrace X \lt c\rbrace]$ and $𝔼[Z^{2}\mathbb{1}\lbrace Z \le c^{\ast}\rbrace] = 𝔼[Z^{2}\mathbb{1}\lbrace Z \lt c^{\ast}\rbrace]$ when applying `Theorem 5.8` and (5.1), with the printed slips $-\sigma\phi(c _ {\ast}) \mapsto -\sigma\phi(c^{\ast})$ and $Z \sim \mathrm{N}(\mu, \sigma^{2}) \mapsto Z \sim \mathrm{N}(0, 1)$ noted above). Location invariance and $\sigma^{2}$-scaling of variance follow from $X^{\ast} = \min(\mu + \sigma Z, \mu + \sigma c^{\ast}) = \mu + \sigma\min(Z, c^{\ast}) = \mu + \sigma Z^{\ast}$ and $X _ {\ast} = \max(\mu + \sigma Z, \mu + \sigma c^{\ast}) = \mu + \sigma\max(Z, c^{\ast}) = \mu + \sigma Z _ {\ast}$ for $Z = (X - \mu)/\sigma \sim \mathrm{N}(0, 1)$. To supply the omitted derivation of the corrected part 4 formula (replacing the misprinted $(c^{\ast2} - 1)(1 - \Phi(c^{\ast})) - c^{\ast}\phi(c^{\ast})$, which gives negative values for $c^{\ast} \gt 0.65$): for $Z _ {\ast} = c^{\ast}\mathbb{1}\lbrace Z \lt c^{\ast}\rbrace + Z\mathbb{1}\lbrace Z \ge c^{\ast}\rbrace$, combining $𝔼[Z^{2}] = 1$ (`Theorem 5.5`) with (5.1) gives $𝔼[Z^{2}\mathbb{1}\lbrace Z \ge c^{\ast}\rbrace] = 1 - \Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast})$, hence $𝔼[Z _ {\ast}^{2}] = c^{\ast2}\Phi(c^{\ast}) + 1 - \Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast}) = 1 + (c^{\ast2} - 1)\Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast})$; subtracting $(𝔼[Z _ {\ast}])^{2} = (c^{\ast}\Phi(c^{\ast}) + \phi(c^{\ast}))^{2}$ (from part 2) and multiplying by $\sigma^{2}$ yields $\mathop{\mathrm{var}}\nolimits[X _ {\ast}] = \sigma^{2}\bigl(1 + (c^{\ast2} - 1)\Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast}) - (c^{\ast}\Phi(c^{\ast}) + \phi(c^{\ast}))^{2}\bigr)$, which also follows directly from part 3 applied to $-X \sim \mathrm{N}(-\mu, \sigma^{2})$ at cutoff $-c$ (where $(-c)^{\ast} = -c^{\ast}$ and $1 - \Phi(-c^{\ast}) = \Phi(c^{\ast}){}$). Furthermore, taking an independent copy $X' \sim \mathrm{N}(\mu, \sigma^{2})$ gives $2\mathop{\mathrm{var}}\nolimits[X _ {\ast}] = 𝔼[(\max(X, c) - \max(X', c))^{2}] \lt 𝔼[(X - X')^{2}] = 2\sigma^{2}$ because $\vert\max(x, c) - \max(x', c)\vert \le \vert x - x'\vert$ everywhere with strict inequality on the positive-probability event $\lbrace X \lt c \lt X'\rbrace$, proving $0 \lt \mathop{\mathrm{var}}\nolimits[X _ {\ast}] \lt \sigma^{2}$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X^{\ast}] \lt \sigma^{2}$ for all $c \in ℝ$ (cf. `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)` and `hansen_2022_econometrics :: Result (27.4 Greene BLP attenuation under normal regressors)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 188-193; proof lines 460-502; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L1181-L1301)
