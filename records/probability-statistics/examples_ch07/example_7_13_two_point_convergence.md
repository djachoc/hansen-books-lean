[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.13 two-point convergence)

**Depends on:** Example (7.3 Example 1 continued), Definition 7.5

**Statement.**
Recall from Section 7.3 the example of a two-point distribution $ℙ\left[Z _ {n}=0\right]=1-p _ {n}$ and $ℙ\left[Z _ {n}=a _ {n}\right]=$ $p _ {n}$. We showed that $Z _ {n}$ converges in probability to zero if either $p _ {n} \rightarrow 0$ or $a _ {n} \rightarrow 0$. This allows, for example, for $a _ {n} \rightarrow \infty$ so long as $p _ {n} \rightarrow 0$. In contrast, in order for $Z _ {n}$ to converge to zero almost surely it is necessary that $a _ {n} \rightarrow 0$.

**Note (addendum).** The passage says that for the two-point sequence to converge to zero almost surely “it is necessary that a_n → 0”. That is not necessary in general: if the probabilities p_n are summable, Z_n is non-zero only finitely often with probability one (Borel-Cantelli), whatever a_n does.

**Note (addendum).** Mathematical completion: Because almost sure convergence depends on the joint law of $(Z _ {n}) _ {n \ge 1}$ on $(\Omega, ℱ, ℙ)$ rather than on marginals alone, the exact criterion depends on the coupling across $n$: under a comonotonic coupling $Z _ {n} = a _ {n}\mathbb{1}\lbrace U \le p _ {n}\rbrace$ with $U \sim U[0, 1]$ and $p _ {n} \to 0$, every $\omega$ with $U(\omega) \gt 0$ satisfies $U(\omega) \gt p _ {n}$ for all sufficiently large $n$, giving $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ even when $\sum _ {n=1}^{\infty} p _ {n} = \infty$ and $a _ {n} \to \infty$ (e.g., $p _ {n} = 1/n$, $a _ {n} = n$). When $(Z _ {n}) _ {n \ge 1}$ are mutually independent across $n$, the first and second Borel–Cantelli lemmas (Bass (2024, Lemma 21.9); Davidson (1994, Lemma 18.2)) show that $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ holds if and only if $\sum _ {n : \vert a _ {n}\vert \gt \epsilon} p _ {n} \lt \infty$ for every ${\epsilon \gt 0}$.

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 427-427; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
