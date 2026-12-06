[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.23

**Depends on:** Procedure (9.18 Monte Carlo simulation), Result (9.18 precision of simulated rejection probabilities), Definition (9.3 Type I error and size)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.23** Let $T$ be a test statistic such that under $ℍ _ {0}, T \underset{d}{\longrightarrow} \chi _ {3}^{2}$. Since $ℙ\left[\chi _ {3}^{2}\gt7.815\right]=0.05$, an asymptotic 5\% test of $ℍ _ {0}$ rejects when $T\gt7.815$. An econometrician is interested in the Type I error of this test when $n=100$ and the data structure is well specified. She performs the following Monte Carlo experiment.

- $B=200$ samples of size $n=100$ are generated from a distribution satisfying $ℍ _ {0}$.
- On each sample, the test statistic $T _ {b}$ is calculated.
- She calculates $\widehat{p}=B^{-1} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace T _ {b}\gt7.815\right\rbrace=0.070$.
- The econometrician concludes that the test $T$ is oversized in this context – it rejects too frequently under $ℍ _ {0}$.

Is her conclusion correct, incorrect, or incomplete? Be specific in your answer.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1248-1255; manuscript p. 254.
