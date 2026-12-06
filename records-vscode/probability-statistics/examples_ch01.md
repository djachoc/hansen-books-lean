<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch01.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 33 entries (33 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (1.3 disjoint die outcomes)

**Depends on:** Definition 1.2

**Statement.**
Take, for example, the roll of a six-sided die which has the possible outcomes \{1,2,3,4,5,6\}. Since the outcomes are mutually disjoint the third Axiom states that $\mathbb{P}[1\text{ or }2]=\mathbb{P}[1]+\mathbb{P}[2]$.

**Note.** Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 76-76; manuscript p. 3.

---

### Example (1.3 overlapping dice events)

**Depends on:** Definition 1.2

**Statement.**
When using the third Axiom it is important to be careful that it is applied only to disjoint events. Take, for example, the roll of a pair of dice. Let $A$ be the event "1 on the first roll" and $B$ the event "1 on the second roll". It is tempting to write $\mathbb{P}$ ["1 on either roll"] $=\mathbb{P}[A \cup B]=\mathbb{P}[A]+\mathbb{P}[B]$ but the second equality is incorrect since $A$ and $B$ are not disjoint. The outcome "1 on both rolls" is an element of both $A$ and $B$.

**Note.** Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 78-78; manuscript p. 3.

---

### Example (1.3 coin probability assignments)

**Depends on:** Definition 1.2

**Statement.**
Any function $\mathbb{P}$ which satisfies the axioms is a valid probability function. Take the coin flip example. One valid probability function sets $\mathbb{P}[H]=0.5$ and $\mathbb{P}[T]=0.5$. (This is typically called a **fair coin**.) A second valid probability function sets $\mathbb{P}[H]=0.6$ and $\mathbb{P}[T]=0.4$. However a function which sets $\mathbb{P}[H]=-0.6$ is not valid (it violates the first axiom), and a function which sets $\mathbb{P}[H]=0.6$ and $\mathbb{P}[T]=0.6$ is not valid (it violates the second axiom).

**Note.** Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 80-80; manuscript p. 3.

---

### Example (1.3 weekly stock returns)

**Depends on:** Definition 1.2

**Statement.**
We illustrate the concept with two real-world examples. The first is from finance. Let $U$ be the event that the S\&P stock index increases in a given week, and let $D$ be the event that the index decreases. This is similar to a coin flip. The sample space is $\{U, D\}$. We compute&#8288;${ }^{2}$ that $\mathbb{P}[U]=0.57$ and $\mathbb{P}[D]=0.43$. The probability 57\% of an increase is somewhat higher than a fair coin. The probability interpretation is that the index will increase in value in 57\% of randomly selected weeks.

**Note.** Manuscript footnote 2 reads “Calculated from a sample of 3584 weekly prices of the S\&P Index between 1950 and 2017.” Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 88-88; manuscript p. 4.

---

### Example (1.3 hourly wages)

**Depends on:** Definition 1.2

**Statement.**
The second example concerns wage rates in the United States. Take a randomly selected wage earner. Let $H$ be the event that their wage rate exceeds \$25/hour and $L$ be the event that their wage rate is less than \$25/hour. Again the structure is similar to a coin flip. We calculate&#8288;${ }^{3}$ that $\mathbb{P}[H]=0.31$ and $\mathbb{P}[L]=0.69$. To interpret this as a probability we can imagine surveying a random individual. Before the survey we know nothing about the individual. Their wage rate is uncertain and random.

**Note (addendum).** Mathematical completion: Defining $H = \{\mathit{wage} > 25\}$ and $L = \{\mathit{wage} < 25\}$ omits the boundary event $\{\mathit{wage} = 25\}$; for $\{H, L\}$ to partition $S$ so that $\mathbb{P}[H] + \mathbb{P}[L] = 1$, either the wage distribution has no point mass at $25$ ($\mathbb{P}[\mathit{wage} = 25] = 0$, as under a continuous wage density in companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`) or $L$ must be defined as the weak-inequality complement $H^{c} = \{\mathit{wage} \le 25\}$.

**Note.** Manuscript footnote 3 reads “Calculated from a sample of 50,742 U.S. wage earners in 2009.” Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 90-90; manuscript p. 4.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (1.4 trivial coin outcomes)

**Depends on:** Definition (1.4 trivial event)

**Statement.**
In the coin flip example we could define the sample space as $S=\{H, T$, Edge, Disappear $\}$ where "Edge" means the coin lands on its edge and "Disappear" means the coin disappears into the air. If $\mathbb{P}[$ Edge $]=0$ and $\mathbb{P}[$ Disappear $]=0$ then these events are trivial.

**Note.** Section 1.4 Properties of the Probability Function. Source passage: Ch_01/Ch_01.md, lines 121-121; manuscript p. 5.

---

### Example (1.5 fair coin and die)

**Depends on:** Definition (1.5 fair coins and dice), Theorem 1.3

**Statement.**
For example, a fair coin satisfies $\mathbb{P}[H]=\mathbb{P}[T]=1 / 2$ and a fair die satisfies $\mathbb{P}[1]=\cdots=\mathbb{P}[6]=1 / 6$.

**Note.** Section 1.5 Equally-Likely Outcomes. Source passage: Ch_01/Ch_01.md, lines 131-131; manuscript p. 5.

---

### Example (1.5 two coin sample spaces)

**Depends on:** Definition (1.2 sample space), Theorem 1.3

**Statement.**
In some contexts deciding which outcomes are symmetric and equally likely can be confusing. Take the two coin example. We could define the sample space as \{HH,TT,HT\} where HT means "one head and one tail". If we guess that all outcomes are equally likely we would set $\mathbb{P}[H H]=1 / 3$, etc. However if we define the sample space as \{HH,TT,HT,TH\} and guess all outcomes are equally likely, we would find $\mathbb{P}[H H]=1 / 4$. Both answers (1/3 and 1/4) cannot be correct. The implication is that we should not apply the principle of equally-likely outcomes simply because there is a list of outcomes. Rather there should be a justifiable reason why the outcomes are equally likely. In this two coin example there is no principled reason for symmetry without further analysis so the property should not be applied. We return to this question in Section 1.8.

**Note.** Section 1.5 Equally-Likely Outcomes. Source passage: Ch_01/Ch_01.md, lines 133-133; manuscript p. 5.

---

### Example (1.6 joint wages and education)

**Depends on:** Example (1.3 hourly wages), Theorem 1.2

**Statement.**
Take two events $H$ and $C$. For concreteness, let $H$ be the event that an individual's wage exceeds \$25/hour and let $C$ be the event that the individual has a college degree. We are interested in the probability of the joint event $H \cap C$. This is " $H$ and $C$ " or in words that the individual's wage exceeds \$25/hour and they have a college degree. Previously we reported that $\mathbb{P}[H]=0.31$. We can similarly calculate that $\mathbb{P}[C]=0.36$. What about the joint event $H \cap C$ ?

From Theorem 1.2 we can deduce that $0 \leq \mathbb{P}[H \cap C] \leq 0.31$. (The upper bound is Bonferroni's inequality.) Thus from the knowledge of $\mathbb{P}[H]$ and $\mathbb{P}[C]$ alone we can bound the joint probability but not determine its value. It turns out that the actual&#8288;${ }^{4}$ probability is $\mathbb{P}[H \cap C]=0.19$.

From the three known probabilities and the properties of Theorem 1.2 we can calculate the probabilities of the various intersections. We display the results in the following chart. The four numbers in the central box are the probabilities of the joint events; for example 0.19 is the probability of both a high wage and a college degree. The largest of the four probabilities is 0.52: the joint event of a low wage and no college degree. The four probabilities sum to one as the events are a partition of the sample space. The sum of the probabilities in each column are reported in the bottom row: the probabilities of a college degree and no degree, respectively. The sums by row are reported in the right-most column: the probabilities of a high and low wage, respectively.

Joint Probabilities: Wages and Education

|  | $C$ | $N$ | Any Education |
| :--- | :--- | :--- | :--- |
| $H$ | 0.19 | 0.12 | 0.31 |
| $L$ | 0.17 | 0.52 | 0.69 |
| Any Wage | 0.36 | 0.64 | 1.00 |

**Note (printed slip).** The text says of the bound $\mathbb{P}[H \cap C] \leq 0.31$ that “The upper bound is Bonferroni’s inequality.” Read the Monotone Probability Inequality (part 4 of Theorem 1.2): $H \cap C \subset H$ gives $\mathbb{P}[H \cap C] \leq \mathbb{P}[H]=0.31$. Bonferroni’s inequality (part 7) is a lower bound, which here is negative ($0.31+0.36-1$) and so adds nothing to $\mathbb{P}[H \cap C] \geq 0$.

**Note (addendum).** Mathematical completion: Taking $L = H^{c}$ and $N = C^{c}$ on $(S, \mathscr{B}, \mathbb{P})$ (for the companion continuous conditional-expectation analysis on the same 2009 CPS sample, see `hansen_2022_econometrics :: Example (2.5 education and wages)`), the sharp Fréchet–Hoeffding bounds on $\mathbb{P}[H \cap C]$ from $\mathbb{P}[H] = 0.31$ and $\mathbb{P}[C] = 0.36$ via axiom 1 of Definition 1.2 and parts 4 and 7 of Theorem 1.2 (cf. `hansen_2022_econometrics :: Result (Monotone Probability Inequality B.22)` and `hansen_2022_econometrics :: Result (Bonferroni's Inequality B.25)`) are $\max(0, \mathbb{P}[H] + \mathbb{P}[C] - 1) \le \mathbb{P}[H \cap C] \le \min(\mathbb{P}[H], \mathbb{P}[C])$, giving $[0, 0.31]$. Once $\mathbb{P}[H \cap C] = 0.19$ is observed, Theorem 1.1 and finite additivity uniquely determine the remaining table entries: $\mathbb{P}[L] = 1 - 0.31 = 0.69$, $\mathbb{P}[N] = 1 - 0.36 = 0.64$, $\mathbb{P}[H \cap N] = \mathbb{P}[H] - \mathbb{P}[H \cap C] = 0.31 - 0.19 = 0.12$, $\mathbb{P}[L \cap C] = \mathbb{P}[C] - \mathbb{P}[H \cap C] = 0.36 - 0.19 = 0.17$, and $\mathbb{P}[L \cap N] = \mathbb{P}[N] - \mathbb{P}[H \cap N] = 0.64 - 0.12 = 0.52$.

**Note.** The table uses L for low wage and N for no college degree, as described in its preceding paragraph. Manuscript footnote 4 reads “Calculated from the same sample of 50,742 U.S. wage earners in 2009.” Section 1.6 Joint Events. Source passage: Ch_01/Ch_01.md, lines 137-149; manuscript p. 5-6.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (1.6 consecutive stock returns)

**Depends on:** Example (1.3 weekly stock returns), Definition 1.1, Definition 1.2

**Statement.**
As another illustration we examine stock price changes. We reported before that the probability of an increase in the S\&P stock index in a given week is 57\%. Now consider the change in the stock index over two sequential weeks. What is the joint probability? We display the results in the following chart. $U_{t}$ means the index increases, $D_{t}$ means the index decreases, $U_{t-1}$ means the index increases in the previous week, and $D_{t-1}$ means that the index decreases in the previous week.

Joint Probabilities: Stock Returns

|  | $U_{t-1}$ | $D_{t-1}$ | Any Past Return |
| :--- | :--- | :--- | :--- |
| $U_{t}$ | 0.322 | 0.245 | 0.567 |
| $D_{t}$ | 0.245 | 0.188 | 0.433 |
| Any Return | 0.567 | 0.433 | 1.00 |


The four numbers in the central box sum to one since they are a partition of the sample space. We can see that the probability that the stock price increases for two weeks in a row is $32 \%$ and that it decreases for two weeks in a row is 19\%. The probability is 25\% for an increase followed by a decrease, and also 25\% for a decrease followed by an increase.

**Note.** Section 1.6 Joint Events. Source passage: Ch_01/Ch_01.md, lines 151-162; manuscript p. 6.

---

### Example (1.7 conditional die roll)

**Depends on:** Definition 1.3, Theorem 1.3

**Statement.**
For example, take the roll of a fair die. Let $A=\{1,2,3,4\}$ and $B=\{4,5,6\}$. The intersection is $A \cap B=\{4\}$ which has probability $\mathbb{P}[A \cap B]=1 / 6$. The probability of $B$ is $\mathbb{P}[B]=1 / 2$. Thus $\mathbb{P}[A \mid B]=(1 / 6) /(1 / 2)=$ 1/3. This can also be calculated by observing that conditional on $B$, the events $\{4\},\{5\}$, and $\{6\}$ each have probability 1/3. Event $A$ only occurs given $B$ if \{4\} occurs. Thus $\mathbb{P}[A \mid B]=\mathbb{P}[4 \mid B]=1 / 3$.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 178-178; manuscript p. 7.

---

### Example (1.7 wages given education)

**Depends on:** Definition 1.3, Example (1.6 joint wages and education)

**Statement.**
Consider our example of wages and college education. From the probabilities reported in the previous section we can calculate that

$$
\mathbb{P}[H \mid C]=\frac{\mathbb{P}[H \cap C]}{\mathbb{P}[C]}=\frac{0.19}{0.36}=0.53
$$

and

$$
\mathbb{P}[H \mid N]=\frac{\mathbb{P}[H \cap N]}{\mathbb{P}[N]}=\frac{0.12}{0.64}=0.19 .
$$

There is a considerable difference in the conditional probability of receiving a high wage conditional on a college degree, 53\% versus 19\%.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 180-192; manuscript p. 7.

---

### Example (1.7 returns given past returns)

**Depends on:** Definition 1.3, Example (1.6 consecutive stock returns)

**Statement.**
As another illustration we examine stock price changes. We calculate that

$$
\mathbb{P}\left[U_{t} \mid U_{t-1}\right]=\frac{\mathbb{P}\left[U_{t} \cap U_{t-1}\right]}{\mathbb{P}\left[U_{t-1}\right]}=\frac{0.322}{0.567}=0.568
$$

and

$$
\mathbb{P}\left[U_{t} \mid D_{t-1}\right]=\frac{\mathbb{P}\left[U_{t} \cap D_{t-1}\right]}{\mathbb{P}\left[D_{t-1}\right]}=\frac{0.245}{0.433}=0.566 .
$$

In this case the two conditional probabilities are essentially identical. Thus the probability of a price increase in a given week is unaffected by the previous week's result. This is an important special case and is explored further in the next section.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 194-206; manuscript p. 7.

---

### Example (1.8 rounded stock probabilities)

**Depends on:** Example (1.7 returns given past returns), Definition 1.4, Theorem 1.4

**Statement.**
Consider the stock index illustration. We found that $\mathbb{P}\left[U_{t} \mid U_{t-1}\right]=0.57$ and $\mathbb{P}\left[U_{t} \mid D_{t-1}\right]=0.57$. This means that the probability of an increase is unaffected by the outcome from the previous week. This satisfies the definition of independence. It follows that the events $U_{t}$ and $U_{t-1}$ are independent.

**Note (addendum).** Mathematical completion: In the unrounded table of `Example (1.6 consecutive stock returns)`, $\mathbb{P}[U_{t} \cap U_{t-1}] = 0.322 \ne 0.321489 = 0.567^{2} = \mathbb{P}[U_{t}]\mathbb{P}[U_{t-1}]$ (and $\mathbb{P}[U_{t} \mid U_{t-1}] = 0.322/0.567 \approx 0.5679$ vs. $\mathbb{P}[U_{t} \mid D_{t-1}] = 0.245/0.433 \approx 0.5658$), so independence holds only approximately after two-decimal rounding. When $\mathbb{P}[U_{t} \mid U_{t-1}] = \mathbb{P}[U_{t} \mid D_{t-1}] = c$ holds exactly with $D_{t-1} = U_{t-1}^{c}$ and $0 < \mathbb{P}[U_{t-1}] < 1$, Theorem 1.5 gives $\mathbb{P}[U_{t}] = c\,\mathbb{P}[U_{t-1}] + c\,\mathbb{P}[D_{t-1}] = c(\mathbb{P}[U_{t-1}] + 1 - \mathbb{P}[U_{t-1}]) = c$, whence $\mathbb{P}[U_{t} \cap U_{t-1}] = \mathbb{P}[U_{t} \mid U_{t-1}]\mathbb{P}[U_{t-1}] = c\,\mathbb{P}[U_{t-1}] = \mathbb{P}[U_{t}]\mathbb{P}[U_{t-1}]$ (Definition 1.4).

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 227-227; manuscript p. 8.

---

### Example (1.8 independent coin flips)

**Depends on:** Definition 1.4

**Statement.**
When events are independent then joint probabilities can be calculated by multiplying individual probabilities. Take two independent coin flips. Write the possible results of the first coin as $\left\{H_{1}, T_{1}\right\}$ and the possible results of the second coin as $\left\{H_{2}, T_{2}\right\}$. Let $p=\mathbb{P}\left[H_{1}\right]$ and $q=\mathbb{P}\left[H_{2}\right]$. We obtain the following chart for the joint probabilities

Joint Probabilities: Independent Events

|  | $H_{1}$ | $T_{1}$ |  |
| :--- | :--- | :--- | :--- |
| $H_{2}$ | $p q$ | $(1-p) q$ | $q$ |
| $T_{2}$ | $p(1-q)$ | $(1-p)(1-q)$ | $1-q$ |
|  | $p$ | $1-p$ | 1 |

The chart shows that the four joint probabilities are determined by $p$ and $q$, the probabilities of the individual coins. The entries in each column sum to $p$ and $1-p$, and the entries in each row sum to $q$ and $1-q$.

**Note (addendum).** Mathematical completion: On the product sample space $S = \{H, T\}^{2}$ (an instance of finite product measure $\mathbb{P}_{1} \otimes \mathbb{P}_{2}$; cf. Bass (2024, Proposition 11.2)), the coordinate events are $H_{1} = \{HH, HT\}$, $T_{1} = H_{1}^{c} = \{TH, TT\}$, $H_{2} = \{HH, TH\}$, and $T_{2} = H_{2}^{c} = \{HT, TT\}$ with $p, q \in [0, 1]$. Independence of $H_{1}$ and $H_{2}$ (Definition 1.4) directly gives $\mathbb{P}[H_{1} \cap H_{2}] = pq$, and the remaining three joint probabilities follow from complement closure (Bass (2024, Proposition 21.7); Theorem 1.1 and part 1 of Theorem 1.2): $\mathbb{P}[T_{1} \cap H_{2}] = \mathbb{P}[H_{2}] - \mathbb{P}[H_{1} \cap H_{2}] = q - pq = (1 - p)q$, $\mathbb{P}[H_{1} \cap T_{2}] = \mathbb{P}[H_{1}] - \mathbb{P}[H_{1} \cap H_{2}] = p(1 - q)$, and $\mathbb{P}[T_{1} \cap T_{2}] = \mathbb{P}[T_{1}] - \mathbb{P}[T_{1} \cap H_{2}] = (1 - p) - (1 - p)q = (1 - p)(1 - q)$.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 229-239; manuscript p. 8.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (1.8 wages under independence)

**Depends on:** Definition 1.4, Example (1.6 joint wages and education), Example (1.7 wages given education)

**Statement.**
For example consider wage rates and college degrees. We have already shown that the conditional probability of a high wage is affected by a college degree, which demonstrates that the two events are dependent. What we now do is see what happens when we calculate the joint probabilities from the individual probabilities under the (false) assumption of independence. The results are shown in the following chart.

Joint Probabilities: Wages and Education

|  | $C$ | $N$ | Any Education |
| :--- | :--- | :--- | :--- |
| $H$ | 0.11 | 0.20 | 0.31 |
| $L$ | 0.25 | 0.44 | 0.69 |
| Any Wage | 0.36 | 0.64 | 1.00 |

The entries in the central box are obtained by multiplication of the individual probabilities, i.e. $\mathbb{P}[H \cap C]=$ $0.31 \times 0.36=0.11$. What we see is that the diagonal entries are much smaller, and the off-diagonal entries are much larger, then the corresponding correct joint probabilities. In this example the joint events $H \cap C$ and $L \cap N$ occur more frequently than that predicted if wages and education were independent.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 243-253; manuscript p. 8.

---

### Example (1.8 two heads)

**Depends on:** Example (1.5 two coin sample spaces), Example (1.8 independent coin flips), Definition (1.5 fair coins and dice), Definition 1.4

**Statement.**
We can use independence to make probability calculations. Take the two coin example. If two sequential fair coin flips are independent then the probability that both are heads is

$$
\mathbb{P}\left[H_{1} \cap H_{2}\right]=\mathbb{P}\left[H_{1}\right] \times \mathbb{P}\left[H_{2}\right]=\frac{1}{2} \times \frac{1}{2}=\frac{1}{4} .
$$

This answers the question raised in Section 1.5. The probability of HH is 1/4, not 1/3. The key is the assumption of independence not how the outcomes are listed.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 255-261; manuscript p. 8.

---

### Example (1.8 two ones)

**Depends on:** Definition (1.5 fair coins and dice), Definition 1.4

**Statement.**
As another example, consider throwing a pair of fair die. If the two die are independent then the probability of two 1's is $\mathbb{P}[1] \times \mathbb{P}[1]=1 / 36$.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 263-263; manuscript p. 9.

---

### Example (1.8 heads on first coin)

**Depends on:** Example (1.8 independent coin flips), Definition (1.5 fair coins and dice), Definition 1.4

**Statement.**
Take, for example, the two coin example and the event $\{H H, H T\}$. This equals \{First coin is $H$, Second coin is either $H$ or $T\}$. If the two coins are independent this has probability

$$
\mathbb{P}[H] \times \mathbb{P}[H \text { or } T]=\frac{1}{2} \times 1=\frac{1}{2} .
$$

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 276-280; manuscript p. 9.

---

### Example (1.8 rolling a seven)

**Depends on:** Definition 1.2, Definition 1.4, Theorem 1.3

**Statement.**
As a bit more complicated example, what is the probability of "rolling a seven" from a pair of die, meaning that the two faces add to seven? We can calculate this as follows. Let $(x, y)$ denote the outcomes from the two (ordered) die. The following outcomes yield a seven: \{(1,6),(2,5),(3,4),(4,3),(5,2),(6,1)\}. The outcomes are disjoint. Thus by the third Axiom the probability of a seven is the sum

$$
\mathbb{P}[7]=\mathbb{P}[1,6]+\mathbb{P}[2,5]+\mathbb{P}[3,4]+\mathbb{P}[4,3]+\mathbb{P}[5,2]+\mathbb{P}[6,1] .
$$

Assume the two die are independent of one another so the probabilities are products. For fair die the above expression equals

$$
\begin{aligned}
& \mathbb{P}[1] \times \mathbb{P}[6]+\mathbb{P}[2] \times \mathbb{P}[5]+\mathbb{P}[3] \times \mathbb{P}[4]+\mathbb{P}[4] \times \mathbb{P}[3]+\mathbb{P}[5] \times \mathbb{P}[2]+\mathbb{P}[6] \times \mathbb{P}[1] \\
& =\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6} \\
& =6 \times \frac{1}{6^{2}} \\
& =\frac{1}{6} .
\end{aligned}
$$

Now suppose that the dice are not fair. Suppose they are independent, but each is weighted so that the probability of a "1" is 2/6 and the probability of a "6" is 0 . We revise the calculation to find

$$
\begin{aligned}
& \mathbb{P}[1] \times \mathbb{P}[6]+\mathbb{P}[2] \times \mathbb{P}[5]+\mathbb{P}[3] \times \mathbb{P}[4]+\mathbb{P}[4] \times \mathbb{P}[3]+\mathbb{P}[5] \times \mathbb{P}[2]+\mathbb{P}[6] \times \mathbb{P}[1] \\
& =\frac{2}{6} \times \frac{0}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{0}{6} \times \frac{2}{6} \\
& =\frac{1}{9} .
\end{aligned}
$$

**Note (addendum).** Mathematical completion: In the weighted-dice calculation, specifying $\mathbb{P}[\{1\}] = 2/6$ and $\mathbb{P}[\{6\}] = 0$ implicitly assumes the remaining four faces $2, 3, 4, 5$ retain probability $1/6$ each (so $\sum_{k=1}^{6} \mathbb{P}[\{k\}] = 2/6 + 4(1/6) + 0 = 1$ satisfies Definition 1.2), since $\mathbb{P}[\{1\}] = 2/6$ and $\mathbb{P}[\{6\}] = 0$ alone determine only $\sum_{k=2}^{5} \mathbb{P}[\{k\}] = 4/6$.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 282-307; manuscript p. 9.

---

### Example (1.9 odd die roll)

**Depends on:** Theorem 1.3, Theorem 1.5

**Statement.**
For example, take the roll of a fair die and the events $A=\{1,3,5\}$ and $B_{j}=\{j\}$. We calculate that

$$
\sum_{i=1}^{6} \mathbb{P}\left[A \mid B_{i}\right] \mathbb{P}\left[B_{i}\right]=1 \times \frac{1}{6}+0 \times \frac{1}{6}+1 \times \frac{1}{6}+0 \times \frac{1}{6}+1 \times \frac{1}{6}+0 \times \frac{1}{6}=\frac{1}{2} .
$$

which equals $\mathbb{P}[A]=1 / 2$ as claimed.

**Note.** Section 1.9 Law of Total Probability. Source passage: Ch_01/Ch_01.md, lines 331-337; manuscript p. 10.

---

### Example (1.10 sports bar crowd)

**Depends on:** Theorem 1.6

**Statement.**
As one example suppose you walk by a sports bar where you see a group of people watching a sports match which involves a popular local team. Suppose you suddenly hear a roar of excitement from the bar. Did the local team just score? To investigate this by Bayes Rule, let $A=\{$ score $\}$ and $B=\{$ crowd roars $\}$. Assume that $\mathbb{P}[A]=1 / 10, \mathbb{P}[B \mid A]=1$ and $\mathbb{P}\left[B \mid A^{c}\right]=1 / 10$ (there are other events which can cause a roar). Then

$$
\mathbb{P}[A \mid B]=\frac{1 \times \frac{1}{10}}{1 \times \frac{1}{10}+\frac{1}{10} \times \frac{9}{10}}=\frac{10}{19} \simeq 53 \% .
$$

This is slightly over one-half. Under these assumptions the roar of the crowd is informative though not definitive&#8288;${ }^{6}$.

**Note.** Manuscript footnote 6 reads “Consequently, it is reasonable to enter the sports bar to learn the truth!” Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 365-371; manuscript p. 10.

---

### Example (1.10 worker screening)

**Depends on:** Theorem 1.6

**Statement.**
As another example suppose there are two types of workers: hard workers $(H)$ and lazy workers $(L)$. Suppose that we know from previous experience that $\mathbb{P}[H]=1 / 4$ and $\mathbb{P}[L]=3 / 4$. Suppose we can administer a screening test to determine if an applicant is a hard worker. Let $T$ be the event that an applicant has a high score on the test. Suppose that $\mathbb{P}[T \mid H]=3 / 4$ and $\mathbb{P}[T \mid L]=1 / 4$. That is, the test has some signal but is not perfect. We are interested in calculating $\mathbb{P}[H \mid T]$, the conditional probability that an applicant is a hard worker, given that they have a high test score. Bayes Rule tells us

$$
\mathbb{P}[H \mid T]=\frac{\mathbb{P}[T \mid H] \mathbb{P}[H]}{\mathbb{P}[T \mid H] \mathbb{P}[H]+\mathbb{P}[T \mid L] \mathbb{P}[L]}=\frac{\frac{3}{4} \times \frac{1}{4}}{\frac{3}{4} \times \frac{1}{4}+\frac{1}{4} \times \frac{3}{4}}=\frac{1}{2} .
$$

The probability the applicant is a hard worker is only $50 \%!$ Does this mean the test is useless? Consider the question: What is the probability an applicant is a hard worker, given that they had a poor (P) test score? We find

$$
\mathbb{P}[H \mid P]=\frac{\mathbb{P}[P \mid H] \mathbb{P}[H]}{\mathbb{P}[P \mid H] \mathbb{P}[H]+\mathbb{P}[P \mid L] \mathbb{P}[L]}=\frac{\frac{1}{4} \times \frac{1}{4}}{\frac{1}{4} \times \frac{1}{4}+\frac{3}{4} \times \frac{3}{4}}=\frac{1}{10} .
$$

This is only 10\%. Thus what the test tells us is that if an applicant scores high we are uncertain about that applicant's work habits, but if an applicant scores low it is unlikely that they are a hard worker.

**Note (addendum).** Mathematical completion: The second calculation implicitly assumes that $\{H, L\}$ and $\{T, P\}$ are measurable binary partitions of the sample space ($L = H^{c}$ and $P = T^{c}$), so applying the conditional complement rule $\mathbb{P}[T^{c} \mid B] = 1 - \mathbb{P}[T \mid B]$ (Definition 1.3 and part 1 of Theorem 1.2) yields $\mathbb{P}[P \mid H] = 1 - 3/4 = 1/4$ and $\mathbb{P}[P \mid L] = 1 - 1/4 = 3/4$; in posterior-odds terms (Theorem 1.6), the prior odds $\mathbb{P}[H]/\mathbb{P}[L] = 1/3$ are multiplied by the likelihood ratio $3$ under $T$ (giving posterior odds $1$, i.e. $\mathbb{P}[H \mid T] = 1/2$) and by $1/3$ under $P$ (giving posterior odds $1/9$, i.e. $\mathbb{P}[H \mid P] = 1/10$).

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 373-385; manuscript p. 11.

---

### Example (1.10 education given wages)

**Depends on:** Theorem 1.6, Example (1.7 wages given education), Example (1.6 joint wages and education)

**Statement.**
To revisit our real-world example of education and wages, recall that we calculated that the probability of a high wage (H) given a college degree (C) is $\mathbb{P}[H \mid C]=0.53$. Applying Bayes Rule we can find the probability that an individual has a college degree given that they have a high wage is

$$
\mathbb{P}[C \mid H]=\frac{\mathbb{P}[H \mid C] \mathbb{P}[C]}{\mathbb{P}[H]}=\frac{0.53 \times 0.36}{0.31}=0.62 .
$$

The probability of a college degree given that they have a low wage (L) is

$$
\mathbb{P}[C \mid L]=\frac{\mathbb{P}[L \mid C] \mathbb{P}[C]}{\mathbb{P}[L]}=\frac{0.47 \times 0.36}{0.69}=0.25 .
$$

Thus given this one piece of information (if the wage is above or below \$25) we have probabilistic information about whether the individual has a college degree.

**Note (addendum).** Mathematical completion: In the second display, $\mathbb{P}[L \mid C] = 0.47$ is obtained from $L = H^{c}$ via $\mathbb{P}[H^{c} \mid C] = 1 - \mathbb{P}[H \mid C] \approx 1 - 0.53 = 0.47$. Using the unrounded joint probabilities from `Example (1.6 joint wages and education)` ($\mathbb{P}[H \cap C] = 0.19$ and $\mathbb{P}[L \cap C] = 0.17$; cf. companion `hansen_2022_econometrics :: Example (2.5 education and wages)`) gives $\mathbb{P}[C \mid H] = 0.19/0.31 = 19/31 \approx 0.6129$ (which rounds to $0.61$, whereas substituting the pre-rounded $0.53$ yields $0.53 \times 0.36/0.31 = 0.1908/0.31 \approx 0.6155 \to 0.62$) and $\mathbb{P}[C \mid L] = 0.17/0.69 = 17/69 \approx 0.2464 \to 0.25$.

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 387-399; manuscript p. 11.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (1.11 clothing outfits)

**Depends on:** Theorem 1.7

**Statement.**
For example, suppose you own ten shirts, three pairs of jeans, five pairs of socks, four coats and two hats. How many clothing outfits can you create, assuming you use one of each category? The answer is $10 \times 3 \times 5 \times 4 \times 2=1200$ distinct outfits&#8288;${ }^{7}$.

**Note.** Manuscript footnote 7 reads “Remember this when you (or a friend) asserts "I have nothing to wear!"” Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 406-406; manuscript p. 11.

---

### Example (1.11 ordering a class)

**Depends on:** Definition (1.11 permutation), Theorem 1.7, Definition (1.11 factorial notation)

**Statement.**
Suppose you take a classroom of 30 students. How many ways can you arrange their order? Each arrangement is called a permutation. To calculate the number of permutations, observe that there are 30 students who can be placed first. Given this choice there are 29 students who can be placed second. Given these two choices there are 28 students for the third position, and so on. The total number of permutations is

$$
30 \times 29 \times \cdots \times 1=30!
$$

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 413-417; manuscript p. 11-12.

---

### Example (1.11 ordered student team)

**Depends on:** Definition (1.11 permutation), Theorem 1.7, Definition (1.11 factorial notation)

**Statement.**
Suppose we are trying to select an ordered five-student team from a 30-student class for a competition. How many ordered groups of five can are there? The calculation is much the same as above, but we stop once the fifth position is filled. Thus the number is

$$
30 \times 29 \times 28 \times 27 \times 26=\frac{30!}{25!} .
$$

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 425-429; manuscript p. 12.

---

### Example (1.11 unordered student teams)

**Depends on:** Definition (1.11 combination), Theorem 1.8, Theorem 1.9

**Statement.**
For example revisit the idea of sending a five-student team for a competition but now assume that the team is unordered. Then the question is: How many five-member teams can we construct from a class of 30 students? In general, how many groups of $K$ objects can be extracted from a group of $N$ objects? We call this the number of combinations.

The extreme cases are easy. If $K=1$ then there are $N$ combinations (each individual student). If $K=N$ then there is one combination (the entire class). The general answer can be found by noting that the number of ordered groups is the number of permutations $P(N, K)$. Each group of $K$ can be ordered $K!$ ways (since this is the number of permutations of a group of $K$ ). This means that the number of unordered groups is $P(N, K) / K!$. We have found the following.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 440-442; manuscript p. 12.

---

### Example (1.12 Powerball tickets)

**Depends on:** Definition (1.12 order and replacement), Result (1.12 counts for four sampling schemes), Theorem 1.3, Theorem 1.12

**Statement.**
Consider the problem of sampling from a finite set. For example, consider a \$2 Powerball lottery ticket which consists of five integers each between 1 and 69. If all five numbers match the winning numbers, the player wins&#8288;${ }^{8}$ \$1 million!

To calculate the probability of winning the lottery we need to count the number of potential tickets. The answer depends on two factors: (1) Can the numbers repeat? (2) Does the order matter? The number of tickets could be four distinct numbers depending on the two choices just described.

We now describe the four sampling problems. We want to find the number of groups of size $K$ which can be taken from $N$ items, e.g. the number of five integers taken from the set $\{1, \ldots, 69\}$.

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

The trick is to recast the question as a different problem. It turns out that the number we are looking for is the same as the number of $N$-tuples of non-negative integers $\left\{x_{1}, \ldots, x_{N}\right\}$ whose sum is $K$. To see this, a lottery ticket (unordered with replacement) can be represented by the number of "1's" $x_{1}$, the number of "2's" $x_{2}$, the number of "3's" $x_{3}$, etc, and we know that the sum of these numbers ( $x_{1}+\cdots+x_{N}$ ) must equal $K$. The solution has a clever name based on the original proof notation.

The proof of the stars and bars theorem is omitted as it is rather tedious.
It does give us the answer to the question we started to address, namely the number of unordered sets taken with replacement. In the powerball example this is

$$
\binom{69+5-1}{5}=\frac{73!}{5!68!}=15,020,334 .
$$

The actual Powerball game uses unordered without replacement sampling. Thus there are about 11 million potential tickets. As each ticket has equal chance of occurring (if the random process is fair) this means the probability of winning is about 1/11,000,000. Since a player wins \$1 million once for every 11 million tickets the expected payout (ignoring the other payouts) is about \$0.09. This is a low payout (considerably below a "fair" bet, given that a ticket costs \$2) but sufficiently high to achieve meaningful interest from players.

**Note (printed slip).** For ordered sampling with replacement the text prints $69^{5}=1,564,031,359$. The correct value is $69^{5}=1,564,031,349$.

**Note.** Manuscript footnote 8 reads “There are also other prizes for other combinations.” Section 1.12 Sampling With and Without Replacement. Source passage: Ch_01/Ch_01.md, lines 464-466, 472-506, 510-515, 527-527; manuscript p. 13-14.

---

### Example (Section 1.13 Poker Hands)

**Depends on:** Theorem 1.3, Theorem 1.10, Definition (1.12 order and replacement)

**Statement.**
A fun application of probability theory is to the game of poker. Similar types of calculations can be useful in economic examples involving multiple choices.

A standard game of poker is played with a 52-card deck containing 13 denominations \{2, 3, 4, 5, 6, 7, 8, 9, 10, Jack, Queen, King, Ace\} in each of four suits \{club, diamond, heart, spade\}. The deck is shuffled (so the order is random) and a player is dealt&#8288;${ }^{9}$ five cards called a "hand". Hands are ranked based on whether there are multiple cards (pair, two pair, 3-of-a-kind, full house, or four-of-a-kind), all five cards in sequence (called a "straight"), or all five cards of the same suit (called a "flush"). Players win if they have the best hand.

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
\frac{13 \times 48}{13 \times 17 \times 5 \times 49 \times 48}=\frac{1}{17 \times 5 \times 49}=\frac{1}{4165} \simeq 0.0 \% .
$$

**Three of a Kind**: Consider the number of hands with three of a specific denomination (such as Aces). There are $\binom{4}{3}=4$ groups of three Aces. There are 48 cards to choose the remaining two. The number of such arrangements is $\binom{48}{2}=\frac{48!}{46!2!}=47 \times 24$. However, this includes pairs. There are twelve denominations each of which has $\binom{4}{2}=6$ pairs, so there are $12 \times 6=72$ pairs. This means the number of two-card arrangements excluding pairs is $47 \times 24-72=44 \times 24$. Hence the number of hands with three Aces and no pair is $4 \times 44 \times 24$. As there are 13 possible denominations the number of hands with a three of a kind is $13 \times 4 \times 44 \times 24$. The probability of drawing a three-of-a-kind is

$$
\frac{13 \times 4 \times 44 \times 24}{13 \times 17 \times 5 \times 49 \times 48}=\frac{88}{17 \times 5 \times 49} \simeq 2.1 \% .
$$

**One pair**: Consider the number of hands with two of a specific denomination (such as a "7"). There are $\binom{4}{2}=6$ pairs of 7's. From the 48 remaining cards the number of three-card arrangements are $\binom{48}{3}=\frac{48!}{45!3!}=23 \times 47 \times 16$. However, this includes three-card groups and two-card pairs. There are twelve denominations. Each has $\binom{4}{3}=4$ three-card groups. Each also has $\binom{4}{2}=6$ pairs and 44 remaining cards from which to select the third card. Thus there are $12 \times(4+6 \times 44)$ three-card arrangements with a either a three-card group or a pair. Subtracting, we find that the number of hands with two 7's and no other pairs is

$$
6 \times(23 \times 47 \times 16-12 \times(4+6 \times 44)) .
$$

Multiplying by 13, the probability of drawing one pair of any denomination is

$$
13 \times \frac{6 \times(23 \times 47 \times 16-12 \times(4+6 \times 44))}{13 \times 17 \times 5 \times 49 \times 48}=\frac{23 \times 47 \times 2-3 \times(2+3 \times 44)}{17 \times 5 \times 49} \simeq 42 \% .
$$

From these simple calculations you can see that if you receive a random hand of five cards you have a good chance of receiving one pair, a small chance of receiving a three-of-a-kind, and a negligible chance of receiving a four-of-a-kind.

**Note (printed slip).** The number of five-card hands is printed as 2,598,560 in three places: at the end of the first display, in the probability 1/2,598,560 that follows it, and in “the total number of hands 2,598,560”. Read 2,598,960, the value of $48 \times 49 \times 5 \times 17 \times 13$ and the denominator printed at the end of the second calculation. The three probabilities computed afterwards use the factored denominator $13 \times 17 \times 5 \times 49 \times 48$ and are not affected.

**Note (addendum).** Mathematical completion: Three details complete the derivations: (1) the sequential calculation $\frac{5}{52}\frac{4}{51}\frac{3}{50}\frac{2}{49}\frac{1}{48} = \binom{52}{5}^{-1} = \frac{1}{2,598,960}$ relies on the five-step conditional probability multiplication rule $\mathbb{P}[\bigcap_{m=1}^{5} E_{m}] = \mathbb{P}[E_{1}]\prod_{m=2}^{5} \mathbb{P}[E_{m} \mid \bigcap_{j=1}^{m-1} E_{j}]$ (see Definition 1.3), where $E_{m}$ is the event that draw $m$ belongs to the fixed 5-card target hand; (2) for Four of a Kind, $1/4165 \approx 0.0002401 \approx 0.024\%$ (printed as $\simeq 0.0\%$ due to rounding to one decimal place of a percent); and (3) poker hand categories here denote mutually exclusive *exact* rank-multiplicity profiles: Three of a Kind counts exact $(3, 1, 1)$ hands (excluding $(3, 2)$ Full Houses, matching $\binom{12}{2}4^{2} = 1056 = 44 \times 24$ non-pair two-card completions) and One Pair counts exact $(2, 1, 1, 1)$ hands (among the $48$ non-pair cards, a $3$-card subset can contain at most one pair, so the $12 \times \binom{4}{3} = 48$ three-of-a-kind subsets and $12 \times \binom{4}{2} \times 44 = 3168$ exact pair-plus-singleton subsets are pairwise disjoint and leave $\binom{48}{3} - 3216 = 17296 - 3216 = 14080 = \binom{12}{3}4^{3}$ distinct-rank triples), and multiplying by $13$ introduces no double counting because $(3, 1, 1)$ and $(2, 1, 1, 1)$ each have a unique repeated denomination.

**Note.** Manuscript footnote 9 reads “A typical game involves additional complications which we ignore.” Section 1.13 Poker Hands. Source passage: Ch_01/Ch_01.md, lines 531-579; manuscript p. 14-16.

---

### Example (1.14 increasing interval union)

**Depends on:** Definition 1.6

**Statement.**
The infinite union in part 3 includes all elements which are an element of $A_{i}$ for some $i$. An example is $\bigcup_{i=1}^{\infty}[0,1-1 / i]=[0,1)$.

**Note (addendum).** Mathematical completion: At $i = 1$, $[0, 1 - 1/1] = [0, 0] = \{0\}$. To prove $\bigcup_{i=1}^{\infty} [0, 1 - 1/i] = [0, 1)$, note first that $1 - 1/i < 1$ for every $i \ge 1$ gives $[0, 1 - 1/i] \subseteq [0, 1)$ and hence $\bigcup_{i=1}^{\infty} [0, 1 - 1/i] \subseteq [0, 1)$; conversely, for any $x \in [0, 1)$, $1 - x > 0$, so by the Archimedean property of $\mathbb{R}$ there exists an integer $i > 1/(1 - x)$ (automatically $i \ge 2$ since $x \ge 0$), yielding $0 \le x < 1 - 1/i$ and thus $x \in [0, 1 - 1/i]$. Under the uniform Lebesgue probability measure on $[0, 1]$ (Davidson (1994, Example 7.3)), the nested intervals $A_{i} = [0, 1 - 1/i]$ increase to $[0, 1)$ and illustrate continuity of probability from below (Bass (2024, Proposition 3.5)): $\mathbb{P}[[0, 1)] = \lim_{i \to \infty}(1 - 1/i) = 1 = \mathbb{P}[[0, 1]]$.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 597-597; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (1.14 coin sigma field)

**Depends on:** Definition (1.14 generated sigma field)

**Statement.**
Take the coin flip example and start with the event $\{H\}$. Its complement is $\{T\}$, their union is $S=\{H, T\}$, and its complement is $\{\varnothing\}$. No further events can be generated. Thus the collection $\{\{\varnothing\},\{H\},\{T\}, S\}$ is a sigma field.

**Note (printed slip).** The text prints the complement of $S$ as $\{\varnothing\}$ and the generated sigma field as $\{\{\varnothing\},\{H\},\{T\}, S\}$. Read $\varnothing$ in both places: the complement of $S$ is the empty set itself, not the set whose single element is the empty set, so the sigma field is $\{\varnothing,\{H\},\{T\}, S\}$.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 604-604; manuscript p. 17.

---

### Example (1.14 interval sigma field)

**Depends on:** Definition (1.14 generated sigma field)

**Statement.**
For an example on the positive real line take the sets [0,1] and (1,2]. Their intersection is $\{\varnothing\}$, union $[0,2]$, and complements $(1, \infty),[0,1] \cup(2, \infty)$, and $(2, \infty)$. A further union is $[0, \infty)$. This collection is a sigma field as no further events can be generated.

**Note (printed slip).** The text prints the intersection of $[0,1]$ and $(1,2]$ as $\{\varnothing\}$. Read $\varnothing$: the two intervals are disjoint, so their intersection is the empty set itself.

**Note (addendum).** Mathematical completion: Here \"positive real line\" must be read as the nonnegative half-line $S = [0, \infty)$ (rather than $(0, \infty)$), since $0 \in [0, 1] \subseteq S$, the complement of $(1, 2]$ in $S$ is $[0, 1] \cup (2, \infty)$, and the full space is $[0, \infty)$. Because $A_{1} = [0, 1]$, $A_{2} = (1, 2]$, and $A_{3} = (2, \infty)$ form a $3$-atom partition of $S = [0, \infty)$, by `Definition (1.14 generated sigma field)` (Bass (2024, Example 2.6)) the $2^{3} = 8$ unions of subsets of $\{A_{1}, A_{2}, A_{3}\}$ — namely $\{\varnothing, [0, 1], (1, 2], (2, \infty), [0, 2], [0, 1] \cup (2, \infty), (1, \infty), [0, \infty)\}$ — constitute the entire generated sigma field.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 606-606; manuscript p. 17.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
