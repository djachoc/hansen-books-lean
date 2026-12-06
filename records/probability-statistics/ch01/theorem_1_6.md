[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.6

**Depends on:** Definition 1.3, Theorem 1.5

**Regime.** Events A and B with positive probabilities as stated. No moment condition.

**Delivers.** Posterior probability from the prior and the two conditional likelihoods.

**Statement.**
**Theorem 1.6 Bayes Rule**. If $ℙ[A]\gt0$ and $ℙ[B]\gt0$ then

$$
    ℙ[A \mid B]=\frac{ℙ[B \mid A] ℙ[A]}{ℙ[B \mid A] ℙ[A]+ℙ\left[B \mid A^{c}\right] ℙ\left[A^{c}\right]} .
$$

**Proof.**
The definition of conditional probability (applied twice) implies

$$
    ℙ[A \cap B]=ℙ[A \mid B] ℙ[B]=ℙ[B \mid A] ℙ[A] .
$$

Solving we find

$$
    ℙ[A \mid B]=\frac{ℙ[B \mid A] ℙ[A]}{ℙ[B]} .
$$

Applying the law of total probability to $ℙ[B]$ using the partition $\left\lbrace A, A _ {c}\right\rbrace$ we obtain the stated result.

**Note (printed slip).** The last sentence of the proof prints the partition as $\left\lbrace A, A _ {c}\right\rbrace$, with $c$ as a subscript. Read $\left\lbrace A, A^{c}\right\rbrace$, the event $A$ and its complement, as in the statement.

**Note (addendum).** Mathematical completion: As printed, the hypotheses $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$ omit the strict upper bound $ℙ[A] \lt 1$ (equivalently $ℙ[A^{c}] = 1 - ℙ[A] \gt 0$, with $A, B \in ℬ$; cf. `ProbabilityTheory.cond_eq_inv_mul_cond_mul` in `Mathlib`): if $ℙ[A] = 1$ (for example $A = S$), then $ℙ[A^{c}] = 0$, so $ℙ[B \mid A^{c}]$ in the denominator is undefined under Definition 1.3 and the binary partition $\lbrace A, A^{c}\rbrace$ violates the positivity hypothesis $ℙ[B _ {i}] \gt 0$ of Theorem 1.5 (though the intermediate two-event Bayes identity $ℙ[A \mid B] = \frac{ℙ[B \mid A]ℙ[A]}{ℙ[B]}$ holds for all $A, B \in ℬ$ with $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$). Under $A, B \in ℬ$ and $0 \lt ℙ[A] \lt 1$, Theorem 1.5 shows $ℙ[B] \gt 0$ is equivalent to $ℙ[B \mid A]ℙ[A] + ℙ[B \mid A^{c}]ℙ[A^{c}] \gt 0$ (i.e., $ℙ[B \mid A] \gt 0$ or $ℙ[B \mid A^{c}] \gt 0$). More generally, replacing $\lbrace A, A^{c}\rbrace$ in the proof by any finite or countably infinite measurable partition $\lbrace A _ {i}\rbrace _ {i \in I} \subseteq ℬ$ with $\sum _ {i \in I} ℙ[A _ {i}] = 1$ and $ℙ[A _ {i}] \gt 0$ for all $i \in I$ (plus $ℙ[B] \gt 0$) yields the **general Bayes' Theorem** $ℙ[A _ {k} \mid B] = \frac{ℙ[B \mid A _ {k}]ℙ[A _ {k}]}{\sum _ {i \in I} ℙ[B \mid A _ {i}]ℙ[A _ {i}]}$ ($k \in I$), and dividing $ℙ[A \mid B]$ by $ℙ[A^{c} \mid B]$ when $0 \lt ℙ[A] \lt 1$ and $ℙ[B \mid A^{c}] \gt 0$ cancels $ℙ[B]$ to give the posterior-odds / Bayes-factor identity $\frac{ℙ[A \mid B]}{ℙ[A^{c} \mid B]} = \frac{ℙ[B \mid A]}{ℙ[B \mid A^{c}]}\frac{ℙ[A]}{ℙ[A^{c}]}$ (cf. `Definition (16.3 posterior density)` and `Definition (16.11 prior odds and Bayes Factor)`).

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 343-347; proof lines 349-361; manuscript p. 10.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L228-L241)
