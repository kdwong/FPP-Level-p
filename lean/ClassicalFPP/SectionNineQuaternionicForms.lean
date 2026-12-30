import AlgebraicFPP.AngularRealization
import AlgebraicFPP.JointNormalization
import ClassicalFPP.SectionNineQuaternionic
import AlgebraicFPP.HCConnectedBottomLayerFormNormalization

/-! The quaternionic transfer with the original form of either sign. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV
open RationalComodule TypeC
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ}
  {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {n : ℕ}
  {W : CompactWeightData P} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha))

local notation "R₀" => ambientPresentation P ha

theorem quaternionic_indefinite
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (realization : Angular.Realized W ha X F) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter)
    (M : Matrices W n) (K : CompactRealization A₀)
    (hP : P.AdjointDefinedOverReal)
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    {μ : Fin n → ℕ} (hm : Antitone μ) (δ : CompactType A₀)
    (hδ : W.IsHighestWeight δ (weight M.q (row μ)))
    (hlow : W.IsLowestJoint (R₀) X.obj.toJointRepresentation δ)
    (horders : ∀ k, HasOrder μ (D.factor k))
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn (P := P) (R₀) X H)
    (transfer : letI := (R₀)
      ∀ G : @Representations.InvariantHermitianForm _ _ _ _ _ _ P.pairCoordinates (R₀) X.obj (P.pairCoordinatesConjugation hP),
      G.toForm.Nondegenerate →
      (∃ u ∈ δ.isotypic (Representations.coaction (P := P.pairCoordinates) (R := (R₀)) X.obj), 0 < (G.toForm u u).re) →
      ∀ k τ, Change μ (D.factor k) τ →
        ∀ θ, W.IsHighestWeight θ (weight M.q (row τ)) → IndexComparison (R₀) X G θ (D.factor k)) :
    IndefiniteOn H (ABPTV.firstLevel (R₀) W X) := by
  obtain ⟨hs,hc⟩ := realization.stages hX ξ hχ
  letI := (R₀)
  let Y := inCoordinates (P := P.pairCoordinates) (R₀) X
  have h₀ : W.IsLowest Y.coaction δ :=
    (W.lowest_joint_iff (R := (R₀)) Y δ).mp hlow
  obtain ⟨b,hb,he,hp⟩ := normalized (coordinateForm (R₀) X H hH) K hH.2.2 δ h₀.1
  let G : @Representations.InvariantHermitianForm _ _ _ _ _ _ P.pairCoordinates (R₀) X.obj (P.pairCoordinatesConjugation hP) :=
    b.toPairForm_of_connected X hP K.algebraicPoints hconn
  have hn := quaternionic_transfer ha X F hX hi hs hno ξ hout hc M K.algebraicPoints hconn
    hm δ hδ horders G (transfer G hb hp)
  exact indefinite_of_normalized (b := H) (c := b.toForm) he
    (lowest_and_negative_neighbor ha X δ h₀ b.toForm hp hn)

end ClassicalFPP.SectionNine
