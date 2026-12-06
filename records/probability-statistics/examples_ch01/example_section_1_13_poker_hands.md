[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (Section 1.13 Poker Hands)

**Depends on:** Theorem 1.3, Theorem 1.10, Definition (1.12 order and replacement)

**Statement.**
A fun application of probability theory is to the game of poker. Similar types of calculations can be useful in economic examples involving multiple choices.

A standard game of poker is played with a 52-card deck containing 13 denominations \{2, 3, 4, 5, 6, 7, 8, 9, 10, Jack, Queen, King, Ace\} in each of four suits \{club, diamond, heart, spade\}. The deck is shuffled (so the order is random) and a player is $\text{dealt}{ }^{9}$ five cards called a "hand". Hands are ranked based on whether there are multiple cards (pair, two pair, 3-of-a-kind, full house, or four-of-a-kind), all five cards in sequence (called a "straight"), or all five cards of the same suit (called a "flush"). Players win if they have the best hand.

We are interested in calculating the probability of receiving a winning hand.

The structure is unordered sampling without replacement. The number of possible poker hands is

$$
    \binom{52}{5}=\frac{52!}{47!5!}=\frac{48 \times 49 \times 50 \times 51 \times 52}{2 \times 3 \times 4 \times 5}=48 \times 49 \times 5 \times 17 \times 13=2,598,560 .
$$

Since the draws are symmetric and random all hands have the same probability of receipt, implying that the probability of receiving any specific hand is 1/2,598,560, an infinitesimally small number.

Another way of calculating this probability is as follows. Imagine picking a specific 5-card hand. The probability of receiving one of the five cards on the first draw is 5/52, the probability of receiving one of the remaining four on the second draw is 4/51, the probability of receiving one of the remaining three on the third draw is 3/50, etc., so the probability of receiving the five card hand is

$$
    \frac{5 \times 4 \times 3 \times 2 \times 1}{52 \times 51 \times 50 \times 49 \times 48}=\frac{1}{13 \times 17 \times 5 \times 49 \times 48}=\frac{1}{2,598,960} .
$$

This is the same.

One way to calculate the probability of a winning hand is to enumerate and count the number of winning hands in each category and then divide by the total number of hands 2,598,560. We give a few examples.

**Four of a Kind**: Consider the number of hands with four of a specific denomination (such as Kings). The hand contains all four Kings plus an additional card which can be any of the remaining 48. Thus there are exactly 48 five-card hands with all four Kings. There are thirteen denominations so there are $13 \times 48=624$ hands with four-of-a-kind. This means that the probability of drawing a four-of-a-kind is

$$
    \frac{13 \times 48}{13 \times 17 \times 5 \times 49 \times 48}=\frac{1}{17 \times 5 \times 49}=\frac{1}{4165} \simeq 0.0 {\char"25} .
$$

**Three of a Kind**: Consider the number of hands with three of a specific denomination (such as Aces). There are $\binom{4}{3}=4$ groups of three Aces. There are 48 cards to choose the remaining two. The number of such arrangements is $\binom{48}{2}=\frac{48!}{46!2!}=47 \times 24$. However, this includes pairs. There are twelve denominations each of which has $\binom{4}{2}=6$ pairs, so there are $12 \times 6=72$ pairs. This means the number of two-card arrangements excluding pairs is $47 \times 24-72=44 \times 24$. Hence the number of hands with three Aces and no pair is ${4 \times 44 \times 24}$. As there are 13 possible denominations the number of hands with a three of a kind is ${13 \times 4 \times 44 \times 24}$. The probability of drawing a three-of-a-kind is

$$
    \frac{13 \times 4 \times 44 \times 24}{13 \times 17 \times 5 \times 49 \times 48}=\frac{88}{17 \times 5 \times 49} \simeq 2.1 {\char"25} .
$$

**One pair**: Consider the number of hands with two of a specific denomination (such as a "7"). There are $\binom{4}{2}=6$ pairs of 7's. From the 48 remaining cards the number of three-card arrangements are $\binom{48}{3}=\frac{48!}{45!3!}=23 \times 47 \times 16$. However, this includes three-card groups and two-card pairs. There are twelve denominations. Each has $\binom{4}{3}=4$ three-card groups. Each also has $\binom{4}{2}=6$ pairs and 44 remaining cards from which to select the third card. Thus there are $12 \times(4+6 \times 44)$ three-card arrangements with a either a three-card group or a pair. Subtracting, we find that the number of hands with two 7's and no other pairs is

$$
    6 \times(23 \times 47 \times 16-12 \times(4+6 \times 44)) .
$$

Multiplying by 13, the probability of drawing one pair of any denomination is

$$
    13 \times \frac{6 \times(23 \times 47 \times 16-12 \times(4+6 \times 44))}{13 \times 17 \times 5 \times 49 \times 48}=\frac{23 \times 47 \times 2-3 \times(2+3 \times 44)}{17 \times 5 \times 49} \simeq 42 {\char"25} .
$$

From these simple calculations you can see that if you receive a random hand of five cards you have a good chance of receiving one pair, a small chance of receiving a three-of-a-kind, and a negligible chance of receiving a four-of-a-kind.

**Note (printed slip).** The number of five-card hands is printed as 2,598,560 in three places: at the end of the first display, in the probability 1/2,598,560 that follows it, and in “the total number of hands 2,598,560”. Read 2,598,960, the value of ${48 \times 49 \times 5 \times 17 \times 13}$ and the denominator printed at the end of the second calculation. The three probabilities computed afterwards use the factored denominator ${13 \times 17 \times 5 \times 49 \times 48}$ and are not affected.

**Note (addendum).** Mathematical completion: Three details complete the derivations: (1) the sequential calculation $\frac{5}{52}\frac{4}{51}\frac{3}{50}\frac{2}{49}\frac{1}{48} = \binom{52}{5}^{-1} = \frac{1}{2,598,960}$ relies on the five-step conditional probability multiplication rule $ℙ[\bigcap _ {m=1}^{5} E _ {m}] = ℙ[E _ {1}]\prod _ {m=2}^{5} ℙ[E _ {m} \mid \bigcap _ {j=1}^{m-1} E _ {j}]$ (see Definition 1.3), where $E _ {m}$ is the event that draw $m$ belongs to the fixed 5-card target hand; (2) for Four of a Kind, $1/4165 \approx 0.0002401 \approx 0.024{\char"25}$ (printed as $\simeq 0.0{\char"25}$ due to rounding to one decimal place of a percent); and (3) poker hand categories here denote mutually exclusive *exact* rank-multiplicity profiles: Three of a Kind counts exact $(3, 1, 1)$ hands (excluding $(3, 2)$ Full Houses, matching $\binom{12}{2}4^{2} = 1056 = 44 \times 24$ non-pair two-card completions) and One Pair counts exact $(2, 1, 1, 1)$ hands (among the ${48}$ non-pair cards, a ${3}$-card subset can contain at most one pair, so the $12 \times \binom{4}{3} = 48$ three-of-a-kind subsets and $12 \times \binom{4}{2} \times 44 = 3168$ exact pair-plus-singleton subsets are pairwise disjoint and leave $\binom{48}{3} - 3216 = 17296 - 3216 = 14080 = \binom{12}{3}4^{3}$ distinct-rank triples), and multiplying by ${13}$ introduces no double counting because $(3, 1, 1)$ and $(2, 1, 1, 1)$ each have a unique repeated denomination.

**Note.** Manuscript footnote 9 reads “A typical game involves additional complications which we ignore.” Section 1.13 Poker Hands. Source passage: Ch_01/Ch_01.md, lines 531-579; manuscript p. 14-16.
