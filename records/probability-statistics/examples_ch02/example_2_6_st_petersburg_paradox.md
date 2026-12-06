[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.6 St. Petersburg Paradox)

**Depends on:** Definition 2.5

**Statement.**
As an example, suppose that $X$ has support points $2^{k}$ for $k=1,2, \ldots$ and has probability mass function $\pi _ {k}=2^{-k}$. This is a valid probability function since

$$
    \sum _ {k=1}^{\infty} \pi _ {k}=\sum _ {k=1}^{\infty} \frac{1}{2^{k}}=\frac{1}{2}+\frac{1}{4}+\frac{1}{8}+\cdots=1 .
$$

The expected value is

$$
    𝔼[X]=\sum _ {k=1}^{\infty} 2^{k} \pi _ {k}=\sum _ {k=1}^{\infty} 2^{k} 2^{-k}=\infty .
$$

This example is known as the **St. Petersburg Paradox** and corresponds to a bet. Toss a fair coin $K$ times until a heads appears. Set the payout as $X=2^{K}$. This means that a player is paid &#8203;\$2 if $K=1$, &#8203;\$4 if $K=2$, &#8203;\$8 if $K=3$, etc. The payout has infinite expectation, as shown above. This game has been called a paradox because few individuals are willing to pay a high price to receive this random payout, despite the fact that the expected value is infinite ${ }^{2}$.

The probability mass function for this payout is displayed in Figure 2.3. You can see how the probability decays slowly in the right tail. Recalling the property of the expected value as equal to the center of mass, this means that if we imagine an infinitely-long board with the probability mass function of Figure 2.3 as weights, there would be no position where you could put a fulcrum such that the board balances. Regardless of where the fulcrum is placed, the board will tilt to the right. The small but increasingly distantly-placed probability mass points dominate.

*[Figure 2.3: image not reproduced; see manuscript p. 27.]*
Figure 2.3: St. Petersburg Paradox

${ }^{2}$ Economists should realize that there is no paradox once you introduce concave utility. If utility is $u(x)=x^{1 / 2}$ then the expected utility of the bet is $\sum _ {k=1}^{\infty} 2^{-k / 2}=2^{-1 / 2} /\left(1-2^{-1 / 2}\right) \simeq 2.41$. The value of the bet (certainty equivalence) is ${\char"24} 5.83$, for this also yields a utility of 2.41.

**Note (addendum).** Mathematical completion: In Footnote 2, applying Definition 2.6 to $u(x) = x^{1/2}$ with $\tau _ {k} = 2^{k}$ and $\pi _ {k} = 2^{-k}$ yields $𝔼[u(X)] = \sum _ {k=1}^{\infty}(2^{k})^{1/2}2^{-k} = \sum _ {k=1}^{\infty}(2^{-1/2})^{k} = \frac{2^{-1/2}}{1 - 2^{-1/2}} = \sqrt{2} + 1 \approx 2.4142$, a convergent geometric series with ratio $r = 2^{-1/2} \in (0, 1)$, and solving $u(c) = c^{1/2} = 𝔼[u(X)]$ gives the exact certainty equivalent $c = (\sqrt{2} + 1)^{2} = 3 + 2\sqrt{2} \approx 5.8284$ (${\char"24}5.83$). Note also Menger's observation that concave utility resolves all variants of the paradox only if $u$ is bounded above: since $x^{1/2}$ is unbounded, escalating payouts to $\widetilde{\tau} _ {k} = 2^{2k}$ restores $𝔼[\widetilde{X}^{1/2}] = \sum _ {k=1}^{\infty}2^{k}2^{-k} = \infty$.

**Note.** Section 2.6 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 175-192, 1544-1544; manuscript p. 26-27.
