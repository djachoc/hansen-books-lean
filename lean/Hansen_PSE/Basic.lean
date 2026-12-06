/-
Shared conventions for the Hansen_PSE formalization.

Put cross-chapter helpers in `Hansen_PSE/Common/*.lean`, not here. This file only fixes the
namespace and records the conventions every chapter file follows.
-/

/-!
Conventions.

(1) Namespace per chapter: `Hansen_PSE.Ch05`, `Hansen_PSE.AppA`.
(2) Declaration names follow the book number: `theorem_5_7`, `result_14_4`, `theorem_1_2_part7`.
  When two results share a number, add a short slug: `result_14_8_inversion`.
(3) Every top-level declaration carries a docstring that starts with the book's exact
  label for the result, e.g. `/-- PSE Result (14.4 exact interval for a normal mean). ... -/`.
(4) No incomplete proofs, no new axioms, no kernel-bypassing tactics or attributes, and no
  unlimited heartbeats.
-/

namespace Hansen_PSE

/-- Marker so the root module is never empty. -/
def formalizationVersion : String := "Hansen_PSE 0.1.0"

end Hansen_PSE
