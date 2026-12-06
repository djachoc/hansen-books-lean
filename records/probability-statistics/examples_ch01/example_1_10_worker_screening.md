[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.10 worker screening)

**Depends on:** Theorem 1.6

**Statement.**
As another example suppose there are two types of workers: hard workers $(H)$ and lazy workers $(L)$. Suppose that we know from previous experience that $ℙ[H]=1 / 4$ and $ℙ[L]=3 / 4$. Suppose we can administer a screening test to determine if an applicant is a hard worker. Let $T$ be the event that an applicant has a high score on the test. Suppose that $ℙ[T \mid H]=3 / 4$ and $ℙ[T \mid L]=1 / 4$. That is, the test has some signal but is not perfect. We are interested in calculating $ℙ[H \mid T]$, the conditional probability that an applicant is a hard worker, given that they have a high test score. Bayes Rule tells us

$$
    ℙ[H \mid T]=\frac{ℙ[T \mid H] ℙ[H]}{ℙ[T \mid H] ℙ[H]+ℙ[T \mid L] ℙ[L]}=\frac{\frac{3}{4} \times \frac{1}{4}}{\frac{3}{4} \times \frac{1}{4}+\frac{1}{4} \times \frac{3}{4}}=\frac{1}{2} .
$$

The probability the applicant is a hard worker is only $50 {\char"25}!$ Does this mean the test is useless? Consider the question: What is the probability an applicant is a hard worker, given that they had a poor (P) test score? We find

$$
    ℙ[H \mid P]=\frac{ℙ[P \mid H] ℙ[H]}{ℙ[P \mid H] ℙ[H]+ℙ[P \mid L] ℙ[L]}=\frac{\frac{1}{4} \times \frac{1}{4}}{\frac{1}{4} \times \frac{1}{4}+\frac{3}{4} \times \frac{3}{4}}=\frac{1}{10} .
$$

This is only 10\%. Thus what the test tells us is that if an applicant scores high we are uncertain about that applicant's work habits, but if an applicant scores low it is unlikely that they are a hard worker.

**Note (addendum).** Mathematical completion: The second calculation implicitly assumes that $\lbrace H, L\rbrace$ and $\lbrace T, P\rbrace$ are measurable binary partitions of the sample space ($L = H^{c}$ and $P = T^{c}$), so applying the conditional complement rule $ℙ[T^{c} \mid B] = 1 - ℙ[T \mid B]$ (Definition 1.3 and part 1 of Theorem 1.2) yields $ℙ[P \mid H] = 1 - 3/4 = 1/4$ and $ℙ[P \mid L] = 1 - 1/4 = 3/4$; in posterior-odds terms (Theorem 1.6), the prior odds $ℙ[H]/ℙ[L] = 1/3$ are multiplied by the likelihood ratio ${3}$ under $T$ (giving posterior odds ${1}$, i.e. $ℙ[H \mid T] = 1/2$) and by ${1}/3$ under $P$ (giving posterior odds ${1}/9$, i.e. $ℙ[H \mid P] = 1/10$).

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 373-385; manuscript p. 11.
