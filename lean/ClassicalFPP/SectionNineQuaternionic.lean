import ClassicalFPP.SectionNineSymplectic
import ClassicalFPP.SectionNineCharacter
import ClassicalFPP.SectionNineFactorIndex
import ClassicalFPP.SectionNineMatrixWeights
import ClassicalFPP.SectionNineMultiplicity

/-! The quaternionic case of Proposition 9.2 on the derived group.
The comparison of indices is on exactly the rows specified by Vogan.
The required tensor occurrence follows from the matrix calculation. -/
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
open ABPTV RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ}

open TypeC
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} 
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {n : ℕ}
  {W : CompactWeightData P} {γ : PairConjugation P.pairCoordinates}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

local notation "R₀" => ambientPresentation P ha


theorem quaternionic_transfer
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val)
    (M : Matrices W n) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    {μ : Fin n → ℕ} (hm : Antitone μ) (δ : CompactType A₀)
    (hδ : W.IsHighestWeight δ (weight M.q (row μ)))
    (horders : ∀ k, HasOrder μ (D.factor k))
    (H : @Representations.InvariantHermitianForm _ _ _ _ _ _ P.pairCoordinates (R₀) X.obj γ)
    (transfer : ∀ k τ, Change μ (D.factor k) τ →
      ∀ θ, W.IsHighestWeight θ (weight M.q (row τ)) → IndexComparison (R₀) X H θ (D.factor k)) :
    letI := (R₀)
    ∃ θ, W.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (R₀)) X.obj), (H.toForm v v).re < 0 := by
  letI := (R₀)
  obtain ⟨k,j,hj⟩ := F.violating_of_outside ha X hX hi hs hno ξ hout hc
  obtain ⟨τ,hτ⟩ := (horders k).change hm (Nat.zero_lt_of_lt j.isLt)
  have he : ∃ θ, W.IsHighestWeight θ (weight M.q (row τ)) ∧ W.IsNeighbor δ θ := by
    cases hτ with
    | complex h _ => exact M.coordinates.complex_neighbor hA hconn hδ h
    | residual h _ => exact M.coordinates.residual_neighbor hA hconn hδ h
  obtain ⟨θ,hθ,hn⟩ := he
  exact ⟨θ,hn,(transfer k τ hτ θ hθ).negative j hj⟩

theorem lowest_and_negative_neighbor (δ : CompactType A₀)
    (hlow : W.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := (R₀)) X.obj) δ)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hpos : ∃ u ∈ δ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (R₀)) X.obj), 0 < (H u u).re)
    (hneg : ∃ θ, W.IsNeighbor δ θ ∧
      ∃ v ∈ θ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (R₀)) X.obj), (H v v).re < 0) :
    IndefiniteOn H (ABPTV.firstLevel (R₀) W X) := by
  obtain ⟨θ,hn,hθ⟩ := hneg
  exact ABPTV.indefinite_firstLevel (R₀) X W H hlow hn hpos hθ

end ClassicalFPP.SectionNine
