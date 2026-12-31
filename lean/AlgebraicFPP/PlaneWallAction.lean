import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOperatorInStages
import ClassicalFPP.CorestrictionTensor

/-! The compact action on the trial type after restriction to the common Levi. -/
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
variable {F : SplitMatrices P r J}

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

local notation "κ" => killingForm ℂ (G)
variable {O : NormalizedData P.pairCoordinates Q} {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
    (S : IsFlag P v (F.H z) O)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y)
open PlaneInduction TauCeti.Comodule

include S in
theorem restricted_action (X : AlgebraicGroupLieAlgebra ℂ C)
    (Y₀ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (h : F.L (Q.inclusion X).val = F.L (P.inclusion Y₀)) :
    rowAction (restricted τ O) (tangentFunctional C X) =
      rowAction τ (tangentFunctional _ Y₀) := by
  have he : O.parabolicData.compact.tangent X = Y₀ := by
    apply P.injective_inclusion
    exact (DFunLike.congr_fun O.parabolicData.compact.inclusion_eq X).symm.trans
      ((DFunLike.congr_fun (S.tangent (F.split z)) X).symm.trans (F.faithful h))
  apply LinearMap.ext
  intro w
  refine (corestrict_coactComponent O.parabolicData.compact.coordinate.toCoalgHom τ
    (tangentFunctional C X) w).trans ?_
  rw [O.parabolicData.compact.tangent_eq,he]
  rfl

variable {Z : Representations.{0} M} {ht : EnvelopingCoaction.PreservesBracket Q.adjoint}
  {ν : PairCharacter N.parabolicData.parabolicPair} {χ : PairCharacter O.parabolicData.parabolicPair}
  {u₀ : ℂ} (U : RelativeSide F d u₀ Z ht ν χ)

include S U in
theorem relative_action (t : AlgebraicGroupLieAlgebra ℂ B)
    (Y₀ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (h : F.L (M.inclusion t).val = F.L (P.inclusion Y₀)) :
    rowAction (restricted τ O) (tangentFunctional C (U.inner.parabolicData.compact.tangent t)) =
      rowAction τ (tangentFunctional _ Y₀) := by
  refine restricted_action S τ _ _ ?_
  exact (congrArg (fun X : W ↦ F.L X.val)
    (DFunLike.congr_fun U.inner.parabolicData.compact.inclusion_eq t).symm).trans
      ((congrArg F.L (U.compatible t)).trans h)

include S in
theorem restricted_k (X : AlgebraicGroupLieAlgebra ℂ C)
    (Y₀ : P.k)
    (h : F.L (Q.inclusion X).val = F.L Y₀.val) :
    rowAction (restricted τ O) (tangentFunctional C X) = P.compactRationalAction τ Y₀ := by
  exact restricted_action S τ X (P.compactTangentEquiv Y₀) (by rw [P.compactTangentEquiv_inclusion,h])

include S U in
theorem relative_k (t : AlgebraicGroupLieAlgebra ℂ B)
    (Y₀ : P.k)
    (h : F.L (M.inclusion t).val = F.L Y₀.val) :
    rowAction (restricted τ O) (tangentFunctional C (U.inner.parabolicData.compact.tangent t)) =
      P.compactRationalAction τ Y₀ := by
  exact relative_action S τ U t (P.compactTangentEquiv Y₀) (by rw [P.compactTangentEquiv_inclusion,h])

#print axioms restricted_k
#print axioms relative_k
#print axioms restricted_action
#print axioms relative_action
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
