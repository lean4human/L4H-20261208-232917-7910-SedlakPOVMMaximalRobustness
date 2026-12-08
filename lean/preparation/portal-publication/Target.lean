import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators ComplexOrder Matrix

/-- A finite POVM has positive semidefinite effects that sum to the identity. -/
def SedlakPOVM.IsPOVM {d : ℕ} {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ a, (A a).PosSemidef) ∧ ∑ a, A a = 1

/-- Independent noise POVMs make the two mixtures marginals of a single joint POVM. -/
def SedlakPOVM.CompatibleAt {d m n : ℕ} (lam : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (F : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (G : Fin m × Fin n → Matrix (Fin d) (Fin d) ℂ),
    IsPOVM E ∧ IsPOVM F ∧ IsPOVM G ∧
      (∀ a, ∑ b, G (a, b) = (1 - lam) • A a + lam • E a) ∧
      (∀ b, ∑ a, G (a, b) = (1 - lam) • B b + lam • F b)

/-- The infimum of the feasible noise weights from Definition 13. -/
noncomputable def SedlakPOVM.robustness {d m n : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ lam ≤ 1 ∧ CompatibleAt lam A B}

/-- The effects associated with the columns of an orthonormal basis matrix. -/
def SedlakPOVM.basisEffects {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Fin d → Matrix (Fin d) (Fin d) ℂ :=
  fun a i j => U i a * star (U j a)

open SedlakPOVM

/-- Appendix H's sharp bound over arbitrary finite outcome counts, attained by a MUB pair. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ (m n : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n → Matrix (Fin d) (Fin d) ℂ),
      0 < m → 0 < n → IsPOVM A → IsPOVM B →
      robustness A B ≤ (1 - 1 / Real.sqrt (d : ℝ)) / 2) ∧
    ∃ U V : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (∀ a b, ‖(Uᴴ * V) a b‖ ^ 2 = 1 / (d : ℝ)) ∧
      IsPOVM (basisEffects U) ∧ IsPOVM (basisEffects V) ∧
      robustness (basisEffects U) (basisEffects V) = (1 - 1 / Real.sqrt (d : ℝ)) / 2
