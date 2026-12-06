[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.11 unordered student teams)

**Depends on:** Definition (1.11 combination), Theorem 1.8, Theorem 1.9

**Statement.**
For example revisit the idea of sending a five-student team for a competition but now assume that the team is unordered. Then the question is: How many five-member teams can we construct from a class of 30 students? In general, how many groups of $K$ objects can be extracted from a group of $N$ objects? We call this the number of combinations.

The extreme cases are easy. If $K=1$ then there are $N$ combinations (each individual student). If $K=N$ then there is one combination (the entire class). The general answer can be found by noting that the number of ordered groups is the number of permutations $P(N, K)$. Each group of $K$ can be ordered $K!$ ways (since this is the number of permutations of a group of $K$ ). This means that the number of unordered groups is $P(N, K) / K!$. We have found the following.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 440-442; manuscript p. 12.
