import Hansen_METRICS.Ch16.JohansenStationaryStack
import Hansen_METRICS.Ch16.JohansenCorrectionInLags

/-! The observed stationary columns in the Model 1 sample. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The observed cointegrating and lagged-difference columns in the common
stack used for joint moment limits. -/
def johansenObservedStationaryStack {Ω : Type*} {m r : ℕ} (n p : ℕ)
    (Y : VectorSeries Ω m) (B : Matrix (Fin m) (Fin r) ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin (r+p*m)) ℝ := fun t j =>
  Sum.elim (fun k => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) k)
    (fun k => johansenLagDesign n p (fun z => Y z ω) t k)
    ((johansenStationaryIndex r p m).symm j)

end Hansen_METRICS.Ch16
