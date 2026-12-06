[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.4 binomial moments)

**Depends on:** Definition (3.4 binomial distribution)

**Regime.** A count from $n$ independent Bernoulli trials with $0\lt p\lt1$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =n p \cr
    \mathop{\mathrm{var}}\nolimits[X] & =n p(1-p) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of binomial moments, MGF, and convolution): Directly from $\pi(x \mid n, p)$ for integer $n \ge 1$, the factorial identity $x\binom{n}{x} = n\binom{n-1}{x-1}$ ($1 \le x \le n$) and Theorem 1.11 give $𝔼[X] = \sum _ {x=1}^{n} x\binom{n}{x}p^{x}(1-p)^{n-x} = np\sum _ {j=0}^{n-1}\binom{n-1}{j}p^{j}(1-p)^{n-1-j} = np$. Similarly, using $x(x-1)\binom{n}{x} = n(n-1)\binom{n-2}{x-2}$ for $2 \le x \le n$ (and $𝔼[X(X-1)] = 0$ when $n = 1$) gives $𝔼[X(X-1)] = n(n-1)p^{2}$, so $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X(X-1)] + 𝔼[X] - (𝔼[X])^{2} = n(n-1)p^{2} + np - n^{2}p^{2} = np(1-p)$ (equivalently, writing $X = \sum _ {i=1}^{n} B _ {i}$ with i.i.d. $B _ {i} \sim \mathop{\mathrm{Bernoulli}}\nolimits(p)$ and applying `Result (3.2 Bernoulli moments)` gives $𝔼[X] = n𝔼[B _ {1}] = n p$ and $\mathop{\mathrm{var}}\nolimits[X] = n\mathop{\mathrm{var}}\nolimits[B _ {1}] = np(1-p){}$). For all $t \in ℝ$, Definition 2.21 and Theorem 1.11 yield the MGF $M _ {X}(t) = \sum _ {x=0}^{n}\binom{n}{x}(pe^{t})^{x}(1-p)^{n-x} = (1 - p + pe^{t})^{n} \lt \infty$; hence by `Result (2.23 MGF characterizes the distribution)`, independent $X _ {1} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {1}, p)$ and $X _ {2} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {2}, p)$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {1} + n _ {2}, p)$.

**Note.** Section 3.4 Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 77-82; manuscript p. 57.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L155-L183)
