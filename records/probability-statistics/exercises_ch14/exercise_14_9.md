[Probability and Statistics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.9

**Depends on:** Definition (14.3 default 95 percent interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.9** Take the Bernoulli model with probability parameter $p$. Let $\widehat{p}=\bar{X} _ {n}$ from a random sample of size $n$.

(a) Find $s(\widehat{p})$ and a default 95\% confidence interval for $p$.

(b) Given $n$ what is the widest possible length of a default $95 {\char"25}$ interval?

(c) Find $n$ such that the length is less than 0.02.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ with $p \in (0, 1)$ and integer $n \ge 1$, form $s(\widehat{p})$ in `Definition 6.11` using the plug-in (maximum-likelihood) estimator of $\mathop{\mathrm{var}}\nolimits[\widehat{p}]$ (using the unbiased sample-variance divisor $n - 1$ would instead require $n \ge 2$), use the default rule (14.1) for the 'default $95{\char"25}$ confidence interval', and in parts (b)–(c) maximize interval length over continuous $\widehat{p} \in [0, 1]$ (for odd $n$, restricting $\widehat{p}$ to $\lbrace0, 1/n, \dots, 1\rbrace$ gives a slightly smaller finite-sample maximum) and find the smallest integer $n \ge 1$ achieving strict length ${\lt 0.02}$.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 385-391; manuscript p. 304.
