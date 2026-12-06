[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.20

**Depends on:** Theorem 6.15

**Regime.** Independent and uniformly integrable observations, r>1.

**Delivers.** Marcinkiewicz weak law for the normalized sum of absolute powers.

**Statement.**
**Theorem 10.20 Marcinkiewicz WLLN** If $u _ {i}$ are independent and uniformly integrable, then for any $r\gt1$, as $n \rightarrow \infty, n^{-r} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert^{r} \xrightarrow[p]{ } 0$.

**Proof.**


$$
    n^{-r} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert^{r} \leq\left(n^{-1} \max _ {1 \leq i \leq n}\left\vert u _ {i}\right\vert\right)^{r-1} \frac{1}{n} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert \xrightarrow[p]{ } 0
$$

by the WLLN, Theorem 6.15, and $r\gt1$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.20`): Remarkably, the **independence hypothesis in `Theorem 10.20` is completely superfluous**—the result holds for *any* (arbitrarily dependent, non-identically distributed) uniformly integrable sequence $\lbrace u _ i\rbrace _ {i \ge 1}$ and any $r \gt 1$! Indeed, uniform integrability $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt M\rbrace] = 0$ implies: (i) choosing $M _ 0 \gt 0$ with $\sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt M _ 0\rbrace] \le 1$, we have $\sup _ {i \ge 1} 𝔼\vert u _ i\vert \le M _ 0 + 1 \lt \infty$, so $𝔼\negthinspace\left[\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert\right] \le M _ 0 + 1$ and Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) gives $\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert = O _ p(1)$ *without* invoking an i.i.d. WLLN; and (ii) for every ${\epsilon \gt 0}$, union bound + Markov gives $ℙ(n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert \gt \epsilon) \le \sum _ {i=1}^n ℙ(\vert u _ i\vert \gt n\epsilon) \le (n\epsilon)^{-1}\sum _ {i=1}^n 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt n\epsilon\rbrace] \le \epsilon^{-1}\sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt n\epsilon\rbrace] \to 0$ as $n \to \infty$ (`Theorem 6.15`, also without independence!). Since $r - 1 \gt 0$, continuous mapping $x \mapsto x^{r-1}$ at ${0}$ gives $(n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert)^{r-1} \xrightarrow{p} 0$, and multiplying by $\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert = O _ p(1)$ yields $0 \le n^{-r}\sum _ {i=1}^n \vert u _ i\vert^r \le (n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert)^{r-1}\negthinspace\left(\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert\right) \xrightarrow{p} 0$. Both remaining hypotheses are sharp: at $r = 1$, $u _ i \equiv 1$ gives $n^{-1}\sum _ {i=1}^n \vert u _ i\vert = 1 \not\to 0$; and if uniform integrability is weakened to bounded $L^1$ ($\sup _ i 𝔼\vert u _ i\vert \le 1$), taking independent $u _ i$ with $ℙ(u _ i = i) = 1/i$ and $ℙ(u _ i = 0) = 1 - 1/i$ satisfies $𝔼\vert u _ i\vert = 1$ for all $i$, yet $ℙ(\max _ {\lfloor n/2 \rfloor \lt i \le n} u _ i \gt n/2) = 1 - \prod _ {i=\lfloor n/2 \rfloor + 1}^n (1 - 1/i) = 1 - \frac{\lfloor n/2 \rfloor}{n} \to \frac{1}{2}$, on which event $n^{-r}\sum _ {i=1}^n \vert u _ i\vert^r \ge 2^{-r} \gt 0$ for every $r \gt 1$!

**Note.** Section 10.31 Technical Proofs. Source passage: Ch_10/Ch_10.md, lines 1634-1634; proof lines 1636-1642; manuscript p. 298.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L70-L203)
