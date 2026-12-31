import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallGrading
import AlgebraicFPP.PlaneWallStages
import AlgebraicFPP.PlaneCoarseCharacter

/-! The relative character is the difference of the ambient exponent and the wall exponent. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a b : Grade r} {N : NormalizedData P.pairCoordinates M}
    (R : IsFlag P u (F.H a.val) N)

    {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
    {z d : Fin r → ℝ} {p q : Fin r ⊕ Fin r}
    {f : C →ₐc[ℂ] B} {I : NormalizedData Q M}
    (hI : InnerFlag.Compatible N f I.parabolicData)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "κ" => killingForm ℂ (G)
variable {O : NormalizedData P.pairCoordinates Q} (T : FlagRefinement N O I)

include R hI T in
theorem relative_evaluation (Z : Representations.{0} M)
    (ht : EnvelopingCoaction.PreservesBracket Q.adjoint) (k : ℂ) (x y : Fin r → ℝ)
    (hfix : (compactPair P u).adjoint.coact (F.H y) = F.H y ⊗ₜ[ℂ] (1:B))
    (ν : PairCharacter N.parabolicData.parabolicPair)
    (χ : PairCharacter O.parabolicData.parabolicPair)
    (hν : ν.value.val = 1) (hχ : χ.value.val = 1)
    (hx : ∀ X, ν.differential X = k * κ (F.H x) X.val)
    (hy : ∀ X, χ.differential X = k * κ (F.H y) X.val) :
    ∃ ξ : PairCharacter I.parabolicData.parabolicPair, ξ.value.val = 1 ∧
      (∀ X, ξ.differential X = k * κ (F.H x) X.val.val - k * κ (F.H y) X.val.val) ∧
      (∀ X, ξ.differential (T.down X) + χ.differential (T.inc X) = ν.differential X) ∧
      O.StagedEvaluation I P.preservesBracket ht χ ξ Z N ν := by
  have hz : ∀ X ∈ V, ⁅F.H y,X⁆ = 0 := by
    rw [R.centralizer]
    exact fun _ h ↦ F.centralizer a y h
  obtain ⟨ψ,hψ,hg⟩ := R.central_character (F.H y) k
    ((cartan_noncompact_iff_complexTheta_neg _).mpr (F.split _)) hz hfix
  have hm : V ≤ N.parabolicData.parabolic := by
    rw [R.parabolic,R.centralizer]
    exact adjointCentralizer_le_nonnegative _
  have hu : Function.Surjective N.parabolicData.projection :=
    fun X ↦ ⟨⟨X.val,hm X.property⟩,Subtype.ext (R.fixed ⟨X.val,hm X.property⟩ X.property)⟩
  have hv : F.H a.val ∈ V := by rw [R.centralizer]; exact lie_self _
  obtain ⟨ξ,hξ,he⟩ := FlagRefinement.relative_character (F := N) I ⟨F.H a.val,hm hv⟩ R.radical hu ν ψ hν hψ
  have hcoh (X : N.parabolicData.parabolic) :
      ξ.differential (T.down X) + χ.differential (T.inc X) = ν.differential X := by
    exact (congrArg (ξ.differential (T.down X) + ·) ((hy (T.inc X)).trans (hg X).symm)).trans
      (he (T.down X) X (T.factors X (T.down X) rfl).symm)
  refine ⟨ξ,hξ,?_,hcoh,T.stages P.preservesBracket ht Z ν χ ξ hν hχ hξ hcoh⟩
  · intro X
    have hh : X.val.val ∈ N.parabolicData.parabolic :=
      (congrArg (fun U : LieSubalgebra ℂ W ↦ X.val ∈ U) hI.parabolic).mp X.property
    let Y : N.parabolicData.parabolic := ⟨_,hh⟩
    apply eq_sub_iff_add_eq.mpr
    exact (congrArg (ξ.differential X + ·) (hg Y).symm).trans
      ((he X Y (hI.projection X Y rfl)).trans (hx Y))

#print axioms relative_evaluation
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
