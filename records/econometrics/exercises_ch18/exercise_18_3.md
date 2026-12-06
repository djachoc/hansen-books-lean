[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.3

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.3 Take the basic difference-in-difference model

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+\delta _ {t}+\varepsilon _ {i t} .
$$

Instead of assuming that $D _ {i t}$ and $\varepsilon _ {i t}$ are independent, assume we have an instrumental variable $Z _ {i t}$ which is independent of $\varepsilon _ {i t}$ but is correlated with $D _ {i t}$. Describe how to estimate $\theta$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Review Section 17.28.

**Note (addendum).** Mathematical completion (problem hypotheses): In a panel with $N \ge 2$ and $T \ge 2$ (and finite second moments of $Y _ {it}, D _ {it}, Z _ {it}, \varepsilon _ {it}$), contemporaneous independence $Z _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \varepsilon _ {it}$ and unconditional correlation $\mathop{\mathrm{cov}}\nolimits(Z _ {it}, D _ {it}) \ne 0$ are insufficient for two-way fixed effects IV consistency because two-way demeaning combines all periods $s \in \lbrace1, \dots, T\rbrace$ and units $j \in \lbrace1, \dots, N\rbrace$ and annihilates purely additive components $a _ {i} + b _ {t}$: assume cross-unit independence across $i$, *strict exogeneity across all periods* $𝔼[Z _ {is}\varepsilon _ {it}] = 0$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (for example $(Z _ {i1}, \dots, Z _ {iT}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (\varepsilon _ {i1}, \dots, \varepsilon _ {iT})$ with $𝔼[\varepsilon _ {it}] = 0$), and *two-way within instrument relevance* $𝔼[\ddot{Z} _ {it}\ddot{D} _ {it}] \ne 0$ (with $𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}] \gt 0$ when $Z _ {i t}$ is a vector; see `Definition (17.28 fixed effects 2SLS model and estimator)`).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 358-364; manuscript p. 667.
