[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.5 randomized test with trivial power)

**Depends on:** Definition (9.3 Type I error and size), Definition (9.5 Type II error and power)

**Statement.**
It is important to consider the power of a test when interpreting hypothesis tests as an overly narrow focus on size can lead to poor decisions. For example, it is easy to design a test which has perfect size yet has trivial power. Specifically, for any hypothesis we can use the following test: Generate a random variable $U \sim U[0,1]$ and reject $ℍ _ {0}$ if $U\lt\alpha$. This test has exact size of $\alpha$. Yet the test also has power precisely equal to $\alpha$. When the power of a test equals the size we say that the test has **trivial power**. Nothing is learned from such a test.

**Note (addendum).** Mathematical completion: Formally, adjoining an auxiliary uniform variable $U \sim \mathrm{U}[0, 1]$ independent of the sample $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ on the product space $(𝒳 _ {n} \times [0, 1],\thinspace P^{\otimes n} \otimes \mathrm{Leb})$ defines the randomized test $\phi(\text{data}, U) = \mathbb{1}\lbrace U \lt \alpha\rbrace$, which satisfies $(P^{\otimes n} \otimes \mathrm{Leb})(U \lt \alpha) = \mathrm{Leb}([0, \alpha)) = \alpha$ for *every* $P \in 𝒫$; thus its uniform finite-sample size is $\sup _ {P \in 𝒫 _ {0}}\pi(P) = \alpha$ and its power is identically $\pi(P) = \alpha$ across $𝒫 _ {1}$ (forming the constant lower benchmark defining unbiased tests $\pi(P) \ge \alpha$).

**Note.** Section 9.5 Type II Error and Power. Source passage: Ch_09/Ch_09.md, lines 153-153; manuscript p. 225.
