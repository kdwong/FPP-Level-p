import SharedGK.Modules.Basic
import AlgebraicFPP.RealGeneralLinearTransfer
import AlgebraicFPP.HermitianAngularRows

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}

/-- Proposition 9.2 over the reals with the Hermitian factors and
the multiplicity comparison of [V86]. The sign characters have been
removed from the residual rows before testing Hermiticity. -/
theorem real_transfer_of_hermitian_factors
    (M : Matrices D n odd) (hN : N = 2*n + odd.toNat) (hm : Admissible N μ)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : ∀ hu : SymmetricExponents (realDegrees μ) u,
      ∃ F : Angular P M.fullCartan (realLists hN hm hu).data,
        OuterStages ha X M.fullCartan F.H₀ F.parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (hf : HasAngularFactors (realDegrees μ) realKind u (fun k F ↦
      ∀ τ, RealChange μ F (decide (k.val = 1)) τ → VoganFactorTransfer R Z H (T.label τ) F))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = realSpectrum hN hm u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨hu,ht⟩ := hf.lists (fun hsym ↦ realLists hN hm hsym)
  obtain ⟨F,hF⟩ := hs hu
  exact real_angular_transfer R ha M hN hm hu F X hX hi hF hno
    T Z H ht Λ e c he hΛ i hgap

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
