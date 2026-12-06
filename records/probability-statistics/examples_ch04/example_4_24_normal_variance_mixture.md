[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.24 normal variance mixture)

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Exercise 2.16

**Statement.**
**Variance Mixtures**. The normal distributions has "thin tails" , meaning that the density decays rapidly to zero. We can create a random variable with thicker tails by a normal variance mixture. Consider the hierarchical model

$$
    \begin{aligned}
    & X \mid Q \sim \mathrm{\nobreakspace N}(0, Q) \cr
    & Q \sim F
    \end{aligned}
$$

for some distribution $F$ such that $𝔼[Q]=1$ and $𝔼\left[Q^{2}\right]=\kappa$. The first four moments of $X$ are

$$
    \begin{aligned}
    𝔼[X] & =𝔼[𝔼[X \mid Q]]=0 \cr
    𝔼\left[X^{2}\right] & =𝔼\left[𝔼\left[X^{2} \mid Q\right]\right]=𝔼[Q]=1 \cr
    𝔼\left[X^{3}\right] & =𝔼\left[𝔼\left[X^{3} \mid Q\right]\right]=0 \cr
    𝔼\left[X^{4}\right] & =𝔼\left[𝔼\left[X^{4} \mid Q\right]\right]=𝔼\left[3 Q^{2}\right]=3 \kappa .
    \end{aligned}
$$

These calculations use the moment properties of the normal which will be introduced in the next chapter. The first three moments of $X$ match those of the standard normal. The fourth moment is ${3 \kappa}$ (see Exercise 2.16) while that of the standard normal is 3. Since ${\kappa \geq 1}$ this means that $X$ can have thicker tails than the standard normal.

**Note (addendum).** Mathematical completion: Because $Q$ serves as a conditional variance, $F$ must be supported on $[0, \infty)$ ($ℙ[Q \ge 0] = 1$, interpreting $\mathrm{N}(0, 0)$ as the point mass $\delta _ {0}$ at ${0}$ when $Q = 0$). Representing $X = \sqrt{Q}\thinspace Z$ with $Z \sim \mathrm{N}(0, 1)$ independent of $Q$ and assuming $𝔼[Q^{2}] = \kappa \lt \infty$, `Theorem 4.5` and `Theorem 5.4` give $𝔼[X^{4}] = 𝔼[Q^{2}]𝔼[Z^{4}] = 3\kappa \lt \infty$, which implies $𝔼\vert X\vert^{k} \lt \infty$ for $k = 1, 2, 3, 4$ (`Theorem 2.11` / `Result (2.26 finiteness of lower moments)`) so `Theorem 4.13` applies legitimately to all four moments. Moreover, $\kappa - 1 = 𝔼[Q^{2}] - (𝔼[Q])^{2} = \mathop{\mathrm{var}}\nolimits[Q] \ge 0$ (`Theorem 2.6`) proves ${\kappa \ge 1}$ directly, with strictly leptokurtic fourth moment ${3\kappa \gt 3}$ if and only if $\mathop{\mathrm{var}}\nolimits[Q] \gt 0$ (`Result (2.16 variance and degeneracy)`).

**Note.** The calculation uses the normal moments from the next chapter. The source also points to Exercise 2.16 after giving the fourth moment. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1480-1500; manuscript p. 107.
