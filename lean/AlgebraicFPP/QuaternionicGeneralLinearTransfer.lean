import SharedGK.Modules.Basic
import AlgebraicFPP.AngularSortedSpectrum
import AlgebraicFPP.QuaternionicAngular
import ClassicalFPP.SectionNineQuaternionic
import AlgebraicFPP.VoganIndexInequality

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

/-- The quaternionic transfer in Proposition 9.2. The sign is obtained on
the full general linear module. Its compact group is the compact group
of the derived pair, on which the noncompact tangent space is traceless. -/
theorem quaternionic_angular_transfer
    (hm : Antitone μ) (hu : SymmetricExponents μ u)
    (F : Angular P C.fullCartan (quaternionicLists hu).data)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C.fullCartan F.H₀ F.parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    {δ : CompactType A₀} (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, Change μ ((quaternionicLists hu).data.factor k) τ →
      ∀ θ, D.IsHighestWeight θ (weight C.q (row τ)) →
        VoganFactorTransfer R Z H θ ((quaternionicLists hu).data.factor k))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = quaternionicSpectrum μ u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, D.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨k,j,hj⟩ := (F.alternative_of_decreasing ha X
    Λ e c he hX hi hs hΛ i hgap).resolve_left hno
  obtain ⟨τ,hτ⟩ := (angular_order hu k).change hm (Nat.zero_lt_of_lt j.isLt)
  have ht : ∃ θ, D.IsHighestWeight θ (weight C.q (row τ)) ∧ D.IsNeighbor δ θ := by
    cases hτ with
    | complex h _ => exact C.coordinates.complex_neighbor hA hconn hδ h
    | residual h _ => exact C.coordinates.residual_neighbor hA hconn hδ h
  obtain ⟨θ,hθ,hn⟩ := ht
  exact ⟨θ,hn,(transfer k τ hτ θ hθ).comparison.negative j hj⟩

/-- The canonical angular coordinates give the same sign comparison. -/
theorem quaternionic_general_linear_transfer
    (hD : D.HasKillingNorm) (hm : Antitone μ) (hu : SymmetricExponents μ u)
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C.fullCartan (C.angular hD hu).H₀ (C.angular hD hu).parameter)
    (hno : ¬ HasProperWeaklyGood ha X)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    {δ : CompactType A₀} (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
    {γ : PairConjugation S} (Z : HC.{0} R.pair)
    (H : (inCoordinates (P := S) R Z).InvariantHermitianForm γ)
    (transfer : ∀ k τ, Change μ ((quaternionicLists hu).data.factor k) τ →
      ∀ θ, D.IsHighestWeight θ (weight C.q (row τ)) →
        VoganFactorTransfer R Z H θ ((quaternionicLists hu).data.factor k))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = quaternionicSpectrum μ u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, D.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 :=
  quaternionic_angular_transfer C R ha hm hu (C.angular hD hu) X hX hi hs hno hA hconn hδ
    Z H transfer Λ e c he hΛ i hgap

end Matrices
end TypeC
end ClassicalFPP.SectionNine
