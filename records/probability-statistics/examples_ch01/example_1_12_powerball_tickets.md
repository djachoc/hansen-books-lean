[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.12 Powerball tickets)

**Depends on:** Definition (1.12 order and replacement), Result (1.12 counts for four sampling schemes), Theorem 1.3, Theorem 1.12

**Statement.**
Consider the problem of sampling from a finite set. For example, consider a &#8203;\$2 Powerball lottery ticket which consists of five integers each between 1 and 69. If all five numbers match the winning numbers, the player $\text{wins}{ }^{8}$ &#8203;\$1 million!

To calculate the probability of winning the lottery we need to count the number of potential tickets. The answer depends on two factors: (1) Can the numbers repeat? (2) Does the order matter? The number of tickets could be four distinct numbers depending on the two choices just described.

We now describe the four sampling problems. We want to find the number of groups of size $K$ which can be taken from $N$ items, e.g. the number of five integers taken from the set ${\lbrace1, \ldots, 69\rbrace}$.

**Ordered, with replacement**. Consider selecting the items in sequence. The first item can be any of the $N$, the second can be any of the $N$, the third can be any of the $N$, etc. So by the counting rule the total number of possible groups is

$$
    N \times N \times \cdots \times N=N^{K} .
$$

In the powerball example this is

$$
    69^{5}=1,564,031,359 .
$$

This is a very large number of potential tickets!

**Ordered, without replacement**. This is the number of permutations $P(N, K)=N!/(N-K)!$ In the powerball example this is

$$
    \frac{69!}{(69-5)!}=\frac{69!}{64!}=69 \times 68 \times 67 \times 66 \times 65=1,348,621,560 .
$$

This is nearly as large as the case with replacement.

**Unordered, without replacement**. This is the number of combinations $N!/ K!(N-K)!$ In the powerball example this is

$$
    \frac{69!}{5!(69-5)!}=11,238,513 .
$$

This is a large number but considerably smaller than the cases of ordered sampling.

**Unordered, with replacement**. This is a tricky computation. It is not $N^{K}$ (ordered with replacement) divided by $K!$ because the number of orderings per group depends on whether or not there are repeats.

The trick is to recast the question as a different problem. It turns out that the number we are looking for is the same as the number of $N$-tuples of non-negative integers $\left\lbrace x _ {1}, \ldots, x _ {N}\right\rbrace$ whose sum is $K$. To see this, a lottery ticket (unordered with replacement) can be represented by the number of "1's" $x _ {1}$, the number of "2's" $x _ {2}$, the number of "3's" $x _ {3}$, etc, and we know that the sum of these numbers ( $x _ {1}+\cdots+x _ {N}$ ) must equal $K$. The solution has a clever name based on the original proof notation.

The proof of the stars and bars theorem is omitted as it is rather tedious.
It does give us the answer to the question we started to address, namely the number of unordered sets taken with replacement. In the powerball example this is

$$
    \binom{69+5-1}{5}=\frac{73!}{5!68!}=15,020,334 .
$$

The actual Powerball game uses unordered without replacement sampling. Thus there are about 11 million potential tickets. As each ticket has equal chance of occurring (if the random process is fair) this means the probability of winning is about 1/11,000,000. Since a player wins &#8203;\$1 million once for every 11 million tickets the expected payout (ignoring the other payouts) is about &#8203;\$0.09. This is a low payout (considerably below a "fair" bet, given that a ticket costs &#8203;\$2) but sufficiently high to achieve meaningful interest from players.

**Note (printed slip).** For ordered sampling with replacement the text prints $69^{5}=1,564,031,359$. The correct value is $69^{5}=1,564,031,349$.

**Note.** Manuscript footnote 8 reads “There are also other prizes for other combinations.” Section 1.12 Sampling With and Without Replacement. Source passage: Ch_01/Ch_01.md, lines 464-466, 472-506, 510-515, 527-527; manuscript p. 13-14.
