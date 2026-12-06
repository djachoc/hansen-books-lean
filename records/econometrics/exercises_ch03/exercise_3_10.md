[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.10

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.16 partitioned regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.10** Show that if $𝑿=\left[𝑿 _ {1} 𝑿 _ {2}\right]$ and $𝑿 _ {1}^{\prime} 𝑿 _ {2}=0$ then $𝑷=𝑷 _ {1}+𝑷 _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$ and $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $n \ge k _ {1} + k _ {2}$) have full column ranks $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {2}) = k _ {2}$ so that $𝑷 _ {1} = 𝑿 _ {1}(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}$, $𝑷 _ {2} = 𝑿 _ {2}(𝑿 _ {2}^{\prime}𝑿 _ {2})^{-1}𝑿 _ {2}^{\prime}$, and $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ exist.

**Note.** The subscript on each projection denotes the projection onto the columns of the corresponding regressor block. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1441-1441; manuscript p. 94.
