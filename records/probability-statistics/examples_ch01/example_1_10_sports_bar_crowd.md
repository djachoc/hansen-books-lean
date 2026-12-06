[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.10 sports bar crowd)

**Depends on:** Theorem 1.6

**Statement.**
As one example suppose you walk by a sports bar where you see a group of people watching a sports match which involves a popular local team. Suppose you suddenly hear a roar of excitement from the bar. Did the local team just score? To investigate this by Bayes Rule, let $A=\lbrace$ score $\rbrace$ and $B=\lbrace$ crowd roars $\rbrace$. Assume that $ℙ[A]=1 / 10, ℙ[B \mid A]=1$ and $ℙ\left[B \mid A^{c}\right]=1 / 10$ (there are other events which can cause a roar). Then

$$
    ℙ[A \mid B]=\frac{1 \times \frac{1}{10}}{1 \times \frac{1}{10}+\frac{1}{10} \times \frac{9}{10}}=\frac{10}{19} \simeq 53 {\char"25} .
$$

This is slightly over one-half. Under these assumptions the roar of the crowd is informative though not $\text{definitive}{ }^{6}$.

**Note.** Manuscript footnote 6 reads “Consequently, it is reasonable to enter the sports bar to learn the truth!” Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 365-371; manuscript p. 10.
