import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDeterminantRecognition
import AlgebraicFPP.ScalarCircleTraceSplitting
import AlgebraicFPP.ScalarCircleMatrixCharacter
import AlgebraicFPP.ScalarCirclePair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open LieAlgebra SectionNine MatrixRealization Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I K J g l : Type} [Fintype I] [DecidableEq I] [Group K] [Group J]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {ρ : Representation ℂ K (I → ℂ)} {τ : Representation ℂ J (I → ℂ)}

variable [FiniteDimensional ℂ g] [IsKilling ℂ g] [Nonempty I]
  (M : MatrixRealization g I) (L : l ≃ₗ⁅ℂ⁆ Matrix I I ℂ)
  (hρ : IsGKModule H ρ (columns M.φ)) (hτ : IsGKModule Q τ (columns L.toLieHom))
  (q : K × ℂˣ →* J) (hq : ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k)

include hρ hτ hq in
/-- The standard representation identifies the two Lie algebras
with the traceless matrices and the full matrix algebra. The conditions
on the compact inclusion and the scalar torus are stated on points. -/
def pairOfMatrices
    (hd : ∀ k, LinearMap.det (ρ k) = 1)
    (he : ∀ j, LinearMap.det (τ j) = 1 → ∃ k, q (k,1) = j)
    (r : Q.group.Coord →ₐc[ℂ] H.group.Coord) (hr : Function.Surjective r)
    (hi : ∀ k b, H.group.point k (r b) = Q.group.point (q (k,1)) b)
    (s : Q.group.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1))
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      Q.group.point (q (1,z 0)) b) : DeterminantPair H Q (Fintype.card I) where
  q := q
  p := M.traceProjection.comp L.toLieHom
  d := traceCharacter.comp L.toLieHom
  det := determinantOfPoints H.group Q.group q s (Fintype.card I) (matrixCharacter τ)
    (regular_matrixCharacter Q.group τ hτ.1) (matrixCharacter_degree q ρ τ hq hd)
    (fun j hj ↦ he j (congrArg Units.val hj)) r hr hi hs
  split := scalar_splitting M L hτ q hq s hs
  adj := projection_equivariant M L hρ hτ q hq
  scalar := traceCharacter_invariant hτ
  tangent X := by
    change M.traceProjection (L (Q.embedding (coordinateTangentMap r X))) = _
    rw [matrix_tangent M L hρ hτ q hq r hi,M.traceProjection_phi]
  zero X := by
    change traceCharacter (L (Q.embedding (coordinateTangentMap r X))) = _
    rw [matrix_tangent M L hρ hτ q hq r hi,M.traceCharacter_phi]

end ABPTV.ScalarCircle
end ClassicalFPP
