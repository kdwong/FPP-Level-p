import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicGeneralLinearTransfer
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
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
variable {μ : Fin n → ℕ} {u : Fin n → ℝ}

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {m : ℕ}
  {l : Type} [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A₀) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

/-- Proposition 9.2 over the quaternions with the Hermitian factors
and signature comparison of [V86]. The same enumeration serves both
translated copies of the residual exponent list in (25). -/
theorem quaternionic_transfer_of_hermitian_factors
    (hm : Antitone μ)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : ∀ hu : SymmetricExponents μ u, ∃ F : Angular P C.fullCartan (quaternionicLists hu).data,
      OuterStages ha X C.fullCartan F.H₀ F.parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    {δ : CompactType A₀} (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (hf : HasAngularFactors μ quaternionicKind u (fun _ F ↦
      ∀ τ, Change μ F τ → ∀ θ, D.IsHighestWeight θ (weight C.q (row τ)) →
        VoganFactorTransfer R Z H θ F))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = quaternionicSpectrum μ u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, D.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨hu,ht⟩ := hf.lists (fun hsym ↦ quaternionicLists hsym)
  obtain ⟨F,hF⟩ := hs hu
  exact quaternionic_angular_transfer C R ha hm hu F X hX hi hF hno hA hconn hδ
    Z H ht Λ e c he hΛ i hgap

end Matrices
end TypeC
end ClassicalFPP.SectionNine
