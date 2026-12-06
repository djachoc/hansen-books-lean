import Hansen_PSE.Ch18.GlivenkoCantelliAndULLN
import Hansen_PSE.Ch18.FCLTCharacterization
import Hansen_PSE.Ch18.EntropyAndAndrewsClasses
import Hansen_PSE.Ch18.DonskerAndKS

/-!
PSE Chapter 18: Empirical Process Theory.

Re-exports the Lean 4 formalizations of all 10 results from Chapter 18 of
Bruce E. Hansen (2022), *Probability and Statistics for Economists*:

* `Hansen_PSE.Ch18.GlivenkoCantelliAndULLN`: `theorem_18_1` (Glivenko-Cantelli),
  `result_18_4_covering_bound_bracketing_numbers`, `theorem_18_2` (Uniform LLN).
* `Hansen_PSE.Ch18.FCLTCharacterization`: `theorem_18_3` (van der Vaart Theorem 18.14
  characterization of outer weak convergence in `ℓ^∞(Θ)`).
* `Hansen_PSE.Ch18.EntropyAndAndrewsClasses`: `theorem_18_4` (bracketing & uniform-entropy
  asymptotic equicontinuity), `theorem_18_5` (`L₂`-oscillation modulus), `theorem_18_6`
  (Andrews classes & permanence), `theorem_18_7` (VC-subgraph uniform entropy & equicontinuity).
* `Hansen_PSE.Ch18.DonskerAndKS`: `theorem_18_8` (classical Donsker theorem in `ℓ^∞(ℝ)`),
  `theorem_18_9` (uniform `[0, 1]` Brownian bridge `W(t) - t W(1)` & Kolmogorov-Smirnov limit).
-/
