[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.6 consecutive stock returns)

**Depends on:** Example (1.3 weekly stock returns), Definition 1.1, Definition 1.2

**Statement.**
As another illustration we examine stock price changes. We reported before that the probability of an increase in the S\&P stock index in a given week is 57\%. Now consider the change in the stock index over two sequential weeks. What is the joint probability? We display the results in the following chart. $U _ {t}$ means the index increases, $D _ {t}$ means the index decreases, $U _ {t-1}$ means the index increases in the previous week, and $D _ {t-1}$ means that the index decreases in the previous week.

Joint Probabilities: Stock Returns

| &nbsp; | $U _ {t-1}$ | $D _ {t-1}$ | Any Past Return |
| :--- | :--- | :--- | :--- |
| $U _ {t}$ | 0.322 | 0.245 | 0.567 |
| $D _ {t}$ | 0.245 | 0.188 | 0.433 |
| Any Return | 0.567 | 0.433 | 1.00 |


The four numbers in the central box sum to one since they are a partition of the sample space. We can see that the probability that the stock price increases for two weeks in a row is $32 {\char"25}$ and that it decreases for two weeks in a row is 19\%. The probability is 25\% for an increase followed by a decrease, and also 25\% for a decrease followed by an increase.

**Note.** Section 1.6 Joint Events. Source passage: Ch_01/Ch_01.md, lines 151-162; manuscript p. 6.
