import ClassicalFPP.SectionNineOrthogonal

/-! Proposition 9.2 for the real general linear group. A specified parity
is attached to each real factor before any determinant twist. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open Rows ABPTV
variable {A l W : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  [AddCommGroup W] [Module ℂ W] (σ : RationalRepresentation A W)
  {n : ℕ} {μ τ ξ : Fin n → ℕ}

variable {γ : PairConjugation P} {Z : HC.{0} R.pair}
  {ι κ : Type} {Λ a : ι → ℝ} {D : SpectralData Λ a κ}

theorem real_transfer_at (T : OrthogonalTypes R σ n) (hm : Admissible n μ)
    (H : (inCoordinates R Z).InvariantHermitianForm γ)
    (parity : κ → Bool) (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (transfer : ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
      IndexComparison R Z H (T.label τ) (D.factor k))
    (k : κ) (i : Fin (D.factor k).n)
    (hi : (D.factor k).kind.dimension < (D.factor k).ν i.castSucc - (D.factor k).ν i.succ) :
    ∃ τ, RealChange μ (D.factor k) (parity k) τ ∧ TensorNeighbor σ (T.label μ) (T.label τ) ∧
      ∃ v ∈ (T.label τ).isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨τ,ht⟩ := (orders k).change hm (Nat.zero_lt_of_lt i.isLt)
  exact ⟨τ,ht,T.neighbor hm ht,(transfer k τ ht).negative i hi⟩

theorem real_transfer {m : ℕ} {Λ a : Fin (m+1) → ℝ} (D : SpectralData Λ a κ)
    (T : OrthogonalTypes R σ n) (hm : Admissible n μ)
    (H : (inCoordinates R Z).InvariantHermitianForm γ)
    (parity : κ → Bool) (orders : ∀ k, RealOrder μ (D.factor k) (parity k))
    (transfer : ∀ k τ, RealChange μ (D.factor k) (parity k) τ →
      IndexComparison R Z H (T.label τ) (D.factor k))
    (hΛ : Antitone Λ) (j : Fin m) (hgap : 1 < Λ j.castSucc - Λ j.succ)
    (hno : ∀ z, ¬D.Outer z) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨k,i,hi⟩ := D.violating hΛ j hgap hno
  obtain ⟨τ,_,ht,hn⟩ := real_transfer_at R σ (D := D) T hm H parity orders transfer k i hi
  exact ⟨T.label τ,ht,hn⟩

end ClassicalFPP.SectionNine
