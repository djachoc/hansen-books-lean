[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.8 independent coin flips)

**Depends on:** Definition 1.4

**Statement.**
When events are independent then joint probabilities can be calculated by multiplying individual probabilities. Take two independent coin flips. Write the possible results of the first coin as $\left\lbrace H _ {1}, T _ {1}\right\rbrace$ and the possible results of the second coin as $\left\lbrace H _ {2}, T _ {2}\right\rbrace$. Let $p=ℙ\left[H _ {1}\right]$ and $q=ℙ\left[H _ {2}\right]$. We obtain the following chart for the joint probabilities

Joint Probabilities: Independent Events

| &nbsp; | $H _ {1}$ | $T _ {1}$ | &nbsp; |
| :--- | :--- | :--- | :--- |
| $H _ {2}$ | $p q$ | $(1-p) q$ | $q$ |
| $T _ {2}$ | $p(1-q)$ | $(1-p)(1-q)$ | ${1}-q$ |
| &nbsp; | $p$ | ${1}-p$ | 1 |

The chart shows that the four joint probabilities are determined by $p$ and $q$, the probabilities of the individual coins. The entries in each column sum to $p$ and ${1}-p$, and the entries in each row sum to $q$ and ${1}-q$.

**Note (addendum).** Mathematical completion: On the product sample space $S = \lbrace H, T\rbrace^{2}$ (an instance of finite product measure $ℙ _ {1} \otimes ℙ _ {2}$; cf. Bass (2024, Proposition 11.2)), the coordinate events are $H _ {1} = \lbrace HH, HT\rbrace$, $T _ {1} = H _ {1}^{c} = \lbrace TH, TT\rbrace$, $H _ {2} = \lbrace HH, TH\rbrace$, and $T _ {2} = H _ {2}^{c} = \lbrace HT, TT\rbrace$ with $p, q \in [0, 1]$. Independence of $H _ {1}$ and $H _ {2}$ (Definition 1.4) directly gives $ℙ[H _ {1} \cap H _ {2}] = pq$, and the remaining three joint probabilities follow from complement closure (Bass (2024, Proposition 21.7); Theorem 1.1 and part 1 of Theorem 1.2): $ℙ[T _ {1} \cap H _ {2}] = ℙ[H _ {2}] - ℙ[H _ {1} \cap H _ {2}] = q - pq = (1 - p)q$, $ℙ[H _ {1} \cap T _ {2}] = ℙ[H _ {1}] - ℙ[H _ {1} \cap H _ {2}] = p(1 - q)$, and $ℙ[T _ {1} \cap T _ {2}] = ℙ[T _ {1}] - ℙ[T _ {1} \cap H _ {2}] = (1 - p) - (1 - p)q = (1 - p)(1 - q)$.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 229-239; manuscript p. 8.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
