<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch01.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 1.1

**Depends on:** Definition 1.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.1** Let $A=\{a, b, c, d\}$ and $B=\{a, c, e, f\}$.

(a) Find $A \cap B$.

(b) Find $A \cup B$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 689-693; manuscript p. 18.

---

### Exercise 1.2

**Depends on:** Definition (1.2 sample space)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.2** Describe the sample space $S$ for the following experiments.

(a) Flip a coin.

(b) Roll a six-sided die.

(c) Roll two six-sided dice.

(d) Shoot six free throws (in basketball).

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 695-703; manuscript p. 18.

---

### Exercise 1.3

**Depends on:** Definition 1.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.3** From a 52-card deck of playing cards draw five cards to make a hand.

(a) Let $A$ be the event "The hand has two Kings". Describe $A^{c}$.

(b) A **straight** is five cards in sequence, e.g. $\{5,6,7,8,9\}$. A **flush** is five cards of the same suit. Let $A$ be the event "The hand is a straight" and $B$ be the event "The hand is 3-of-a-kind". Are $A$ and $B$ disjoint or not disjoint?

(c) Let $A$ be the event "The hand is a straight" and $B$ be the event "The hand is flush". Are $A$ and $B$ disjoint or not disjoint?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume unordered five-card hands drawn from a standard 52-card playing deck ($S$ of cardinality $\binom{52}{5}$). In part (a), specify whether \"has two Kings\" means *exact* two Kings or *at least* two Kings; in parts (b) and (c), follow the literal suit-agnostic definition of a **straight** (five cards of consecutive ranks, specifying whether Ace-low $\{\text{Ace}, 2, 3, 4, 5\}$ and Ace-high $\{10, \text{Jack}, \text{Queen}, \text{King}, \text{Ace}\}$ are allowed without wrap-around) and order-agnostic definition of a **flush** (five cards of the same suit) given in the exercise statement.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 705-711; manuscript p. 18-19.

---

### Exercise 1.4

**Depends on:** Definition 1.1, Theorem 1.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.4** For events $A$ and $B$, express "either $A$ or $B$ but not both" as a formula in terms of $\mathbb{P}[A], \mathbb{P}[B]$, and $\mathbb{P}[A \cap B]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $A, B \in \mathscr{B}$ are events in a probability space $(S, \mathscr{B}, \mathbb{P})$, and read the prompt as asking for the probability $\mathbb{P}[\text{either } A \text{ or } B \text{ but not both}]$ expressed in terms of $\mathbb{P}[A]$, $\mathbb{P}[B]$, and $\mathbb{P}[A \cap B]$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 713-713; manuscript p. 19.

---

### Exercise 1.5

**Depends on:** Definition 1.1, Definition 1.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.5** If $\mathbb{P}[A]=1 / 2$ and $\mathbb{P}[B]=2 / 3$, can $A$ and $B$ be disjoint? Explain.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 715-715; manuscript p. 19.

---

### Exercise 1.6

**Depends on:** Definition 1.1, Definition 1.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.6** Prove that $\mathbb{P}[A \cup B]=\mathbb{P}[A]+\mathbb{P}[B]-\mathbb{P}[A \cap B]$.

**Note.** Asks for a proof of part 5 of Theorem 1.2. Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 717-717; manuscript p. 19.

---

### Exercise 1.7

**Depends on:** Definition 1.1, Definition 1.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.7** Show that $\mathbb{P}[A \cap B] \leq \mathbb{P}[A] \leq \mathbb{P}[A \cup B] \leq \mathbb{P}[A]+\mathbb{P}[B]$.

**Note.** Asks for the monotonicity bounds on an intersection and union and the union bound. Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 719-719; manuscript p. 19.

---

### Exercise 1.8

**Depends on:** Definition 1.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.8** Suppose $A \cap B=A$. Can $A$ and $B$ be independent? If so, give the appropriate condition.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 721-721; manuscript p. 19.

---

### Exercise 1.9

**Depends on:** Definition 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.9** Prove that

$$
\mathbb{P}[A \cap B \cap C]=\mathbb{P}[A \mid B \cap C] \mathbb{P}[B \mid C] \mathbb{P}[C] .
$$

Assume $\mathbb{P}[C]>0$ and $\mathbb{P}[B \cap C]>0$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 723-729; manuscript p. 19.

---

### Exercise 1.10

**Depends on:** Definition 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.10** Is $\mathbb{P}[A \mid B] \leq \mathbb{P}[A], \mathbb{P}[A \mid B] \geq \mathbb{P}[A]$ or is neither necessarily true?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $A, B \in \mathscr{B}$ are events in a probability space $(S, \mathscr{B}, \mathbb{P})$ with $\mathbb{P}[B] > 0$ so that $\mathbb{P}[A \mid B]$ is well-defined under Definition 1.3.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 731-731; manuscript p. 19.

---

### Exercise 1.11

**Depends on:** Definition 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.11** Give an example where $\mathbb{P}[A]>0$ yet $\mathbb{P}[A \mid B]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Specify a probability space $(S, \mathscr{B}, \mathbb{P})$ and events $A, B \in \mathscr{B}$ satisfying both $\mathbb{P}[A] > 0$ and $\mathbb{P}[B] > 0$, since $\mathbb{P}[A \mid B]$ requires $\mathbb{P}[B] > 0$ under Definition 1.3.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 733-733; manuscript p. 19.

---

### Exercise 1.12

**Depends on:** Definition 1.3, Theorem 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.12** Calculate the following probabilities concerning a standard 52-card playing deck.

(a) Drawing a King with one card.

(b) Drawing a King on the second card, conditional on a King on the first card.

(c) Drawing two Kings with two cards.

(d) Drawing a King on the second card, conditional on the first card is not a King.

(e) Drawing a King on the second card, when the first card is placed face down (so is unknown).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a well-shuffled standard 52-card deck (containing 4 Kings and 48 non-Kings) from which cards are drawn uniformly without replacement, so all $52$ single-card outcomes in (a) and all $52 \times 51$ ordered two-card outcomes in (b)–(e) are equally likely.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 735-745; manuscript p. 19.

---

### Exercise 1.13

**Depends on:** Theorem 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.13** You are on a game show, and the host shows you five doors marked A, B, C, D, and E. The host says that a prize is behind one of the doors, and you win the prize if you select the correct door. Given the stated information, what probability distribution would you use for modeling the distribution of the correct door?

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 747-747; manuscript p. 19.

---

### Exercise 1.14

**Depends on:** Definition (1.5 fair coins and dice), Definition 1.3, Definition 1.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.14** Calculate the following probabilities, assuming fair coins and dice.

(a) Getting three heads in a row from three coin flips.

(b) Getting a heads given that the previous coin was a tails.

(c) From two coin flips getting two heads given that at least one coin is a heads.

(d) Rolling a six from a pair of dice.

(e) Rolling "snakes eyes" from a pair of dice. (Getting a pair of ones.)

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to fair marginal probabilities (Definition 1.2 and `Definition (1.5 fair coins and dice)`), assume that successive coin flips in (a)–(c) are mutually independent and that the two six-sided dice in (d)–(e) are independent; in part (d), following `Example (1.8 rolling a seven)`, \"rolling a six from a pair of dice\" means that the two face values sum to $6$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 749-759; manuscript p. 19.

---

### Exercise 1.15

**Depends on:** Theorem 1.3, Theorem 1.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.15** If four random cards are dealt from a deck of playing cards, what is the probability that all four are Aces?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a standard 52-card playing deck (containing 4 Aces) from which the four cards are dealt uniformly without replacement.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 761-761; manuscript p. 19.

---

### Exercise 1.16

**Depends on:** Theorem 1.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.16** Suppose that the unconditional probability of a disease is 0.0025. A screening test for this disease has a detection rate of 0.9, and has a false positive rate of 0.01. Given that the screening test returns positive, what is the conditional probability of having the disease?

**Note (addendum).** Mathematical completion (problem hypotheses): Let $D \in \mathscr{B}$ be the event of having the disease ($\mathbb{P}[D] = 0.0025$) and $T \in \mathscr{B}$ be the event that the screening test returns positive; here \"detection rate\" means $\mathbb{P}[T \mid D] = 0.9$ and \"false positive rate\" means $\mathbb{P}[T \mid D^{c}] = 0.01$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 763-763; manuscript p. 20.

---

### Exercise 1.17

**Depends on:** Theorem 1.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.17** Suppose 1\% of athletes use banned steroids. Suppose a drug test has a detection rate of $40 \%$ and a false positive rate of $1 \%$. If an athlete tests positive what is the conditional probability that the athlete has taken banned steroids?

**Note (addendum).** Mathematical completion (problem hypotheses): Let $U \in \mathscr{B}$ be the event that an athlete uses banned steroids ($\mathbb{P}[U] = 0.01$) and $T \in \mathscr{B}$ be the event of a positive drug test; here \"detection rate\" means $\mathbb{P}[T \mid U] = 0.40$ and \"false positive rate\" means $\mathbb{P}[T \mid U^{c}] = 0.01$.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 765-765; manuscript p. 20.

---

### Exercise 1.18

**Depends on:** Definition 1.3, Definition 1.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.18** Sometimes we use the concept of **conditional independence**. The definition is as follows: let $A, B, C$ be three events with positive probabilities. Then $A$ and $B$ are conditionally independent given $C$ if $\mathbb{P}[A \cap B \mid C]=\mathbb{P}[A \mid C] \mathbb{P}[B \mid C]$. Consider the experiment of tossing two dice. Let $A=\{$ First die is 6&#8288;$\}$, $B=\{$ Second die is 6&#8288;$\}$, and $C=\{$ Both dice are the same $\}$. Show that $A$ and $B$ are independent (unconditionally), but $A$ and $B$ are dependent given $C$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the two-dice experiment, assume two fair, independent six-sided dice (so all $36$ ordered pairs in $\{1, \dots, 6\}^{2}$ have probability $1/36$). Note also that in the general definition of conditional independence of $A, B \in \mathscr{B}$ given $C \in \mathscr{B}$, only $\mathbb{P}[C] > 0$ is required for $\mathbb{P}[A \cap B \mid C] = \mathbb{P}[A \mid C]\mathbb{P}[B \mid C]$ to be well-defined under Definition 1.3.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 767-767; manuscript p. 20.

---

### Exercise 1.19

**Depends on:** Theorem 1.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.19 Monte Hall**. This is a famous (and surprisingly difficult) problem based on an old U.S. television game show "Let's Make a Deal hosted by Monte Hall". A standard part of the show ran as follows: A contestant was asked to select from one of three identical doors: A, B, and C. Behind one of the three doors there was a prize. If the contestant selected the correct door they would receive the prize. The contestant picked one door (say A) but it is not immediately opened. To increase the drama the host opened one of the two remaining doors (say door B) revealing that that door does not have the prize. The host then made the offer: "You have the option to switch your choice" (e.g. to switch to door C). You can imagine that the contestant may have made one of reasonings (a)-(c) below. Comment on each of these three reasonings. Are they correct?

(a) "When I selected door A the probability that it has the prize was 1/3. No information was revealed. So the probability that Door A has the prize remains 1/3."

(b) "The original probability was 1/3 on each door. Now that door B is eliminated, doors A and C each have each probability of 1/2. It does not matter if I stay with A or switch to C."

(c) "The host inadvertently revealed information. If door C had the prize, he was forced to open door B. If door B had the prize he would have been forced to open door C. Thus it is quite likely that door C has the prize."

(d) Assume a prior probability for each door of 1/3. Calculate the posterior probability that door A and door C have the prize. What choice do you recommend for the contestant?

**Note (addendum).** Part (d) cannot be computed from the stated information alone. When door A holds the prize the host may open either B or C, and the exercise does not say how he chooses; the posterior probabilities depend on that choice. The customary assumption is that he then opens B or C with probability 1/2 each.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the addendum on uniform tie-breaking when door A holds the prize, the standard Monty Hall protocol (Selvin (1975)) also assumes that the contestant's initial choice is independent of the prize location and that the host knows where the prize is and is required by the game rules always to open an unchosen non-prize door and always to offer the switch.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 769-777; manuscript p. 20.

**Note (references).** (1) Selvin, Steve (1975): “A problem in probability,” letter to the editor, *The American Statistician*, 29, 67. · [DOI 10.1080/00031305.1975.10479121](https://doi.org/10.1080/00031305.1975.10479121) (DOI of the Letters to the Editor section, pp. 67-71)

---

### Exercise 1.20

**Depends on:** Theorem 1.3, Definition 1.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.20** In the game of blackjack you are dealt two cards from a standard playing deck. Your score is the sum of the value of the two cards, where numbered cards have the value given by their number, face cards (Jack, Queen, King) each receive 10 points, and an Ace either 1 or 11 (player can choose). A **blackjack** is receiving a score of 21 from two cards, thus an Ace and any card worth 10 points.

(a) What is the probability of receiving a blackjack?

(b) The dealer is dealt one of his cards face down and one face up. Suppose the "show" card is an Ace. What is the probability the dealer has a blackjack? (For simplicity assume you have not seen any other cards.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a single well-shuffled standard 52-card deck (containing 4 Aces and $16$ ten-point cards: the four $10$'s, Jacks, Queens, and Kings) dealt uniformly without replacement, and in part (b) take the conditioning event to be specifically that the designated face-up (\"show\") card is an Ace.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 779-783; manuscript p. 20.

---

### Exercise 1.21

**Depends on:** Theorem 1.3, Theorem 1.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.21** Consider drawing five cards at random from a standard deck of playing cards. Calculate the following probabilities.

(a) A straight (five cards in sequence, suit not relevant).

(b) A flush (five cards of the same suit, order not relevant).

(c) A full house (3-of-a-kind and a pair, e.g. three Kings and two "3's".

**Note (addendum).** Mathematical completion (problem hypotheses): Assume five cards are drawn uniformly without replacement from a standard 52-card deck. Unique numerical answers in (a) and (b) also require fixing two poker conventions: (1) whether an Ace may serve as both the lowest card ($\{\text{Ace}, 2, 3, 4, 5\}$) and the highest card ($\{10, \text{Jack}, \text{Queen}, \text{King}, \text{Ace}\}$) with wrap-around sequences disallowed, and (2) whether straight flushes are included in \"straight\" and \"flush\" (as literal \"suit not relevant\" and \"order not relevant\" indicate) or excluded as a separate higher poker category.

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 785-791; manuscript p. 20-21.

---

### Exercise 1.22

**Depends on:** Definition 1.3, Theorem 1.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 1.22** In the poker game "Five Card Draw" a player first receives five cards drawn at random. The player decides to discard some of their cards and then receives replacement cards. Assume a player is dealt a hand with one pair and three unrelated cards and decides to discard the three unrelated cards to obtain replacements. Calculate the following conditional probabilities for the resulting hand after the replacements are made.

(a) Obtaining a four-of-a-kind.

(b) Obtaining a three-of-a-kind.

(c) Obtaining two pairs.

(d) Obtaining a straight or a flush.

(e) Ending with one pair.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the initial five-card hand has exact one-pair rank profile $(2, 1, 1, 1)$ (one pair plus three cards of three distinct other denominations), that the three replacement cards are drawn uniformly without replacement from the $47$ remaining unseen cards of the 52-card deck (discarded cards are not returned to the draw pile), and that, as in `Example (Section 1.13 Poker Hands)`, the categories in (a)–(e) denote mutually exclusive exact poker hand ranks (in particular, a full house $(3, 2)$ is a separate rank excluded from both three-of-a-kind in (b) and two pairs in (c)).

**Note.** Section 1.16 Exercises. Source passage: Ch_01/Ch_01.md, lines 793-803; manuscript p. 21.
