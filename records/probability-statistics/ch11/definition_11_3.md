[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition 11.3

**Depends on:** none

**Statement.**
**Definition 11.3** We say that a sequence of random variables $Z _ {n}$ **converges in probability** to the interval $[a, b]$ with $a \leq b$, as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ }[a, b]$, if for all ${\epsilon\gt0}$

$$
    ℙ\left[a-\epsilon \leq Z _ {n} \leq b+\epsilon\right] \underset{p}{\longrightarrow} 1 .
$$

**Note (printed slip).** The displayed condition prints ℙ[a − ε ≤ Zₙ ≤ b + ε] →ₚ 1 with a convergence-in-probability arrow; because these probabilities are deterministic numbers, read ordinary convergence ℙ[a − ε ≤ Zₙ ≤ b + ε] → 1.

**Note (addendum).** Mathematical completion: Defining the continuous point-to-interval distance $\mathop{\mathrm{dist}}\nolimits(z, [a, b]) := \inf _ {u \in [a, b]}\vert z - u\vert = \max(a - z, z - b, 0)$ for finite $a \le b$, we have $\lbrace a - \epsilon \le Z _ {n} \le b + \epsilon\rbrace = \lbrace\mathop{\mathrm{dist}}\nolimits(Z _ {n}, [a, b]) \le \epsilon\rbrace$ for every ${\epsilon \gt 0}$, so $Z _ {n} \xrightarrow{p} [a, b]$ is equivalent to ordinary convergence in probability $\mathop{\mathrm{dist}}\nolimits(Z _ {n}, [a, b]) \xrightarrow{p} 0$ in the sense of Definition 7.2 (and reduces to $Z _ {n} \xrightarrow{p} a$ when $a = b$; cf. van der Vaart (1998, Theorem 5.14)).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 976-980; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
