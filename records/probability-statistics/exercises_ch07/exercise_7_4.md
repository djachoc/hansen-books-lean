[Probability and Statistics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.4

**Depends on:** Definition 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.4** Consider a random variable $Z _ {n}$ with the probability distribution

$$
    Z _ {n}=\left\lbrace\begin{array}{cc}
    -n & \text { with probability } 1 / n \cr
    0 & \text { with probability } 1-2 / n \cr
    n & \text { with probability } 1 / n .
    \end{array}\right.
$$

(a) Does $Z _ {n} \rightarrow _ {p} 0$ as $n \rightarrow \infty$ ?

(b) Calculate $𝔼\left[Z _ {n}\right]$.

(c) Calculate $\mathop{\mathrm{var}}\nolimits\left[Z _ {n}\right]$.

(d) Now suppose the distribution is

$$
    Z _ {n}=\left\lbrace\begin{array}{lr}
    0 & \text { with probability } 1-1 / n \cr
    n & \text { with probability } 1 / n .
    \end{array}\right.
$$

Calculate $𝔼\left[Z _ {n}\right]$.

(e) Conclude that $Z _ {n} \rightarrow _ {p} 0$ as $n \rightarrow \infty$ and $𝔼\left[Z _ {n}\right] \rightarrow 0$ are unrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): In the first display (parts (a)–(c)), assume $n \ge 2$ so that the atom probability $1 - 2 / n \ge 0$ is non-negative (in part (d), $n \ge 1$ suffices). In part (e), 'unrelated' means logical independence across sequences of integrable random variables: neither $Z _ {n} \xrightarrow{p} 0 \implies 𝔼[Z _ {n}] \to 0$ nor $𝔼[Z _ {n}] \to 0 \implies Z _ {n} \xrightarrow{p} 0$ holds in general.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 622-649; manuscript p. 162-163.
