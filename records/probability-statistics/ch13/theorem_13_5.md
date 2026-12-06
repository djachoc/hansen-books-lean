[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.5

**Depends on:** Definition 13.3, Definition 13.6, Definition 13.7, Definition (13.10 likelihood ratio statistic for simple hypotheses)

**Regime.** Simple null and simple alternative with joint densities and tests of equal size α, no moment condition.

**Delivers.** Greatest power among tests with the same size.

**Statement.**
**Theorem 13.5** **Neyman-Pearson Lemma**. Among all tests of a simple null hypothesis against a simple alternative hypothesis with size $\alpha$, the likelihood ratio test has the greatest power.

**Proof.**
Write the joint density of the observations as $f(x \mid \theta)$ for $x \in ℝ^{n m}$. The likelihood function is $L _ {n}(\theta)=f(X \mid \theta)$. We are testing the simple null $ℍ _ {0}: \theta=\theta _ {0}$ against the simple alternative $ℍ _ {1}: \theta=\theta _ {1}$ given a fixed significance level $\alpha$. The likelihood ratio test rejects $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right)\gt c$ where $c$ is selected so that

$$
    ℙ\left[\left.\frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)}\gt c \right\rvert\thinspace \theta _ {0}\right]=\alpha .
$$

Let $\left.\psi _ {a}(x)=\mathbb{1}\left\lbrace f\left(x \mid \theta _ {1}\right)\right)\gt c f\left(x \mid \theta _ {0}\right)\right\rbrace$ be the likelihood ratio test function. That is, $\psi _ {a}(X)=1$ when the likelihood ratio test rejects and $\psi _ {a}(X)=0$ otherwise. Let $\psi _ {b}(x)$ be the test function for any other test with size $\alpha$. Since both tests have size $\alpha$

$$
    ℙ\left[\psi _ {a}(X)=1 \mid \theta _ {0}\right]=ℙ\left[\psi _ {b}(X)=1 \mid \theta _ {0}\right]=\alpha .
$$

We can write this as

$$
    \int \psi _ {a}(x) f\left(x \mid \theta _ {0}\right) d x=\int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x=\alpha . \qquad (13.6)
$$

The power of the likelihood ratio test is

$$
    \begin{aligned}
    ℙ\left[\left.\frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)}\gt c \right\rvert\thinspace \theta _ {1}\right] & =\int \psi _ {a}(x) f\left(x \mid \theta _ {1}\right) d x \cr
    & =\int \psi _ {a}(x) f\left(x \mid \theta _ {1}\right) d x-c\left(\int \psi _ {a}(x) f\left(x \mid \theta _ {0}\right) d x-\int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x\right) \cr
    & =\int \psi _ {a}(x)\left(f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\right) d x+c \int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x \cr
    & \geq \int \psi _ {b}(x)\left(f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\right) d x+c \int \psi _ {b}(x) f\left(x \mid \theta _ {0}\right) d x \cr
    & =\int \psi _ {b}(x) f\left(x \mid \theta _ {1}\right) d x \cr
    & =\pi _ {b}\left(\theta _ {1}\right) .
    \end{aligned}
$$

The second equality uses (13.6). The inequality in line four holds because if $f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\gt0$ then $\psi _ {a}(x)=1 \geq \psi _ {b}(x)$. If $f\left(x \mid \theta _ {1}\right)-c f\left(x \mid \theta _ {0}\right)\lt0$ then $\psi _ {a}(x)=0 \geq-\psi _ {b}(x)$. The final expression (line six) is the power of the test $\psi _ {b}$. This shows that the power of the likelihood ratio test is greater than the power of the test $\psi _ {b}$. This means that the LR test has higher power than any other test with the same size.

**Note (printed slip).** The indicator definition prints an extra closing parenthesis after the first density. The comparison is between the two densities.

**Note (addendum).** Mathematical completion (general measure-theoretic Neyman-Pearson Lemma; Neyman and Pearson (1933); Lehmann and Romano (2005, Theorem 3.2.1)): The printed proof assumes Lebesgue densities on $ℝ^{n m}$, assumes a non-randomized cutoff $c$ achieves exact size $ℙ _ {\theta _ {0}}[f(X \mid \theta _ {1}) \gt c f(X \mid \theta _ {0})] = \alpha$ (which fails whenever the likelihood ratio has atoms: for $X \sim \mathrm{Bernoulli}(\theta)$ with $n = 1$, $\theta _ {0} = 0.5$, $\theta _ {1} = 0.8$, and $\alpha = 0.05$, $ℙ _ {\theta _ {0}}[f _ {1}(X) \gt c f _ {0}(X)] \in \lbrace0, 0.5, 1\rbrace$ never equals ${0.05}$), omits the boundary event $\lbrace f _ {1} = c f _ {0}\rbrace$ in line 4, and compares only against $\text{exact-size-}\alpha$ indicator tests rather than all randomized $\text{level-}\alpha$ tests. *General Radon-Nikodym formulation and complete proof*: Let $P _ {0}, P _ {1}$ be **arbitrary** probability measures on any measurable space $(𝒳, 𝒜)$. Define the finite dominating measure $\mu := P _ {0} + P _ {1}$; since $P _ {0} \ll \mu$ and $P _ {1} \ll \mu$, Bass (2024, Theorem 13.4) yields measurable Radon-Nikodym densities $f _ {0} = dP _ {0}/d\mu \ge 0$ and $f _ {1} = dP _ {1}/d\mu \ge 0$. Consider all measurable (possibly randomized) tests $\phi : 𝒳 \to [0, 1]$. For $\alpha \in (0, 1)$, $R(t) := P _ {0}(\lbrace f _ {1} \gt t f _ {0}\rbrace)$ ($t \ge 0$) is nonincreasing and right-continuous by continuity of $P _ {0}$ from below (as $t \downarrow t _ {0}$ the sets $\lbrace f _ {1} \gt t f _ {0}\rbrace$ increase to $\lbrace f _ {1} \gt t _ {0} f _ {0}\rbrace$), with $\lim _ {t \to \infty} R(t) = P _ {0}(\lbrace f _ {0} = 0, f _ {1} \gt 0\rbrace) = \int _ {\lbrace f _ {0}=0, f _ {1}\gt0\rbrace} f _ {0}\thinspace d\mu = 0$; hence $k := \inf\lbrace t \ge 0 : R(t) \le \alpha\rbrace \in [0, \infty)$ is finite and satisfies $R(k) \le \alpha \le P _ {0}(\lbrace f _ {1} \ge k f _ {0}\rbrace)$ (if $k = 0$, $P _ {0}(\lbrace f _ {1} \ge 0\rbrace) = 1 \gt \alpha$; if $k \gt 0$, $\lim _ {m \to \infty} R(k - 1/m) = P _ {0}(\lbrace f _ {1} \ge k f _ {0}\rbrace) \ge \alpha$ since $P _ {0}(\lbrace f _ {0} = 0\rbrace) = 0$). Define $\phi _ {\mathrm{NP}}(x) = 1$ on $\lbrace f _ {1}(x) \gt k f _ {0}(x)\rbrace$ (note $\lbrace f _ {0} = 0 \lt f _ {1}\rbrace \subseteq \lbrace f _ {1} \gt k f _ {0}\rbrace$ since $k \ge 0$, avoiding division by zero), $\phi _ {\mathrm{NP}}(x) = 0$ on $\lbrace f _ {1}(x) \lt k f _ {0}(x)\rbrace$, and constant boundary randomization $\phi _ {\mathrm{NP}}(x) = \gamma$ on $\lbrace f _ {1}(x) = k f _ {0}(x)\rbrace$, where $\gamma = 0$ if $P _ {0}(\lbrace f _ {1} = k f _ {0}\rbrace) = 0$ and $\gamma = (\alpha - R(k))/P _ {0}(\lbrace f _ {1} = k f _ {0}\rbrace) \in [0, 1]$ otherwise; then $𝔼 _ {P _ {0}}[\phi _ {\mathrm{NP}}] = \int \phi _ {\mathrm{NP}} f _ {0}\thinspace d\mu = \alpha$. For **any** $\text{level-}\alpha$ measurable test $\phi : 𝒳 \to [0, 1]$ ($\int \phi f _ {0}\thinspace d\mu \le \alpha$), the pointwise inequality $(f _ {1}(x) - k f _ {0}(x))(\phi _ {\mathrm{NP}}(x) - \phi(x)) \ge 0$ holds for **every** $x \in 𝒳$ (when $f _ {1} \gt k f _ {0}$, $\phi _ {\mathrm{NP}} = 1 \ge \phi$; when $f _ {1} \lt k f _ {0}$, $\phi _ {\mathrm{NP}} = 0 \le \phi$; when $f _ {1} = k f _ {0}$, the first factor is ${0}$). Integrating with respect to $\mu$ and using $k \ge 0$ yields $𝔼 _ {P _ {1}}[\phi _ {\mathrm{NP}}] - 𝔼 _ {P _ {1}}[\phi] = \int (\phi _ {\mathrm{NP}} - \phi)f _ {1}\thinspace d\mu \ge k\int (\phi _ {\mathrm{NP}} - \phi)f _ {0}\thinspace d\mu = k(\alpha - 𝔼 _ {P _ {0}}[\phi]) \ge 0$, establishing optimality over all $\text{level-}\alpha$ tests. Moreover (*necessity/uniqueness*), if a $\text{level-}\alpha$ test $\phi$ attains $𝔼 _ {P _ {1}}[\phi] = 𝔼 _ {P _ {1}}[\phi _ {\mathrm{NP}}]$, the nonnegative integrand $(f _ {1} - k f _ {0})(\phi _ {\mathrm{NP}} - \phi)$ must vanish $\mu$-a.e., so $\phi = \phi _ {\mathrm{NP}}$ $(P _ {0} + P _ {1})$-a.e. on $\lbrace f _ {1} \ne k f _ {0}\rbrace$ (and if $k \gt 0$, $𝔼 _ {P _ {0}}[\phi] = \alpha$).

**Note.** The argument on folio 286 precedes the theorem. It equates the null rejection probabilities and compares the two integrals under the alternative. Section 13.11 Neyman-Pearson Lemma. Source passage: Ch_13/Ch_13.md, lines 486-486; proof lines 453-484; manuscript p. 287.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy and Egon S. Pearson (1933): “On the problem of the most efficient tests of statistical hypotheses,” *Philosophical Transactions of the Royal Society of London, Series A*, 231, 289-337. · [DOI 10.1098/rsta.1933.0009](https://doi.org/10.1098/rsta.1933.0009)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L564-L587). Also: [`theorem_13_5_necessity`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L589-L613)
