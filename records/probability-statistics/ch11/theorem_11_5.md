[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.5

**Depends on:** Definition (11.12 empirical distribution function), Exercise 11.11

**Regime.** i.i.d. random vectors, fixed evaluation point, no moment condition on X.

**Delivers.** Pointwise normal limit of the centered EDF with variance F(x)(1−F(x)).

**Statement.**
**Theorem 11.5** If $X _ {i} \in ℝ^{m}$ are i.i.d. then for any $x \in ℝ^{m}$, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(F _ {n}(x)-F(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, F(x)(1-F(x))) .
$$

**Proof.** Not proved in source. Exercise 11.11 says: “Prove Theorem 11.5.”

**Note (addendum).** Mathematical completion (omitted proof of pointwise EDF asymptotic normality): Fix $x \in ℝ^{m}$ and set $Y _ {i} := \mathbb{1}\lbrace X _ {i} \le x\rbrace$ for $i = 1, \dots, n$. Because $X _ {1}, \dots, X _ {n}$ are i.i.d. and $\prod _ {j=1}^{m}(-\infty, x _ {j}]$ is Borel measurable, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(F(x))$ random variables (`Result (6.2 transformations of an i.i.d. sample)`, `Result (3.2 Bernoulli moments)`) with $𝔼[Y _ {i}] = F(x)$, $𝔼[Y _ {i}^{2}] = F(x) \le 1 \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[Y _ {i}] = F(x) - F(x)^{2} = F(x)(1 - F(x))$, and $F _ {n}(x) = \bar{Y} _ {n}$. When $0 \lt F(x) \lt 1$, Theorem 8.3 directly yields $\sqrt{n}(F _ {n}(x) - F(x)) \xrightarrow{d} \mathrm{N}(0, F(x)(1 - F(x)))$. At the degenerate boundary values $F(x) \in \lbrace0, 1\rbrace$, $ℙ[Y _ {i} = F(x)] = 1$ for every $i$, so $\sqrt{n}(F _ {n}(x) - F(x)) = 0$ almost surely for all $n$ and converges trivially to the point mass $\delta _ {0} = \mathrm{N}(0, 0)$ (`Result (8.2 convergence to a constant)`). By `Result (11.12 pointwise EDF consistency)` and Theorem 7.7, $F _ {n}(x)(1 - F _ {n}(x)) \xrightarrow{p} F(x)(1 - F(x))$ consistently estimates the asymptotic variance. More generally, for any $x^{(1)}, \dots, x^{(L)} \in ℝ^{m}$, applying Theorem 8.5 to $(\mathbb{1}\lbrace X _ {i} \le x^{(1)}\rbrace, \dots, \mathbb{1}\lbrace X _ {i} \le x^{(L)}\rbrace)^{\prime}$ gives joint convergence to $\mathrm{N}(0, 𝑪)$ with $C _ {ab} = F(x^{(a)} \wedge x^{(b)}) - F(x^{(a)})F(x^{(b)})$, and for $m = 1$ Donsker's theorem (Theorem 18.8; van der Vaart (1998, Theorem 19.3)) strengthens this to functional convergence $\sqrt{n}(F _ {n} - F) \rightsquigarrow 𝔾 _ {F}$ in $\ell^{\infty}(ℝ)$.

**Note.** Exercise 11.11 is marked UNVERIFIED (an exercise posed without a solution). Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 899-903; manuscript p. 241.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L141-L206)
