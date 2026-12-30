import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleMatrixAction
import AlgebraicFPP.LinearTraceProjection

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

include hτ hq in
theorem scalar_splitting
    (s : Q.group.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1))
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      Q.group.point (q (1,z 0)) b) :
    Splitting (M.traceProjection.comp L.toLieHom) (traceCharacter.comp L.toLieHom)
      (Q.embedding (axis Q.group s)) := by
  have ht : L (Q.embedding (axis Q.group s)) = 1 := by
    have h := identity_on_scalar hτ q hq s hs
    change L.toLieHom _ = _
    rw [← arrayOf_columns,h]
    exact map_one LinearMap.toMatrixAlgEquiv'
  refine ⟨M.trace_splitting.onto.comp L.surjective,?_,?_,?_⟩
  · intro x y hp hd
    exact L.injective (M.trace_splitting.separate _ _ hp hd)
  · change M.traceProjection (L _) = 0
    rw [ht,M.trace_splitting.projected]
  · change traceCharacter (L _) = 1
    rw [ht,traceCharacter_one]

include hρ hτ hq in
theorem projection_equivariant (k : K) (t : ℂˣ) (x : l) :
    M.traceProjection (L (Q.adjoint (q (k,t)) x)) =
      H.adjoint k (M.traceProjection (L x)) := by
  apply M.injective
  rw [M.phi_traceProjection,array_conjugation hρ,M.phi_traceProjection]
  change L.toLieHom (Q.adjoint (q (k,t)) x) -
    traceCharacter (L.toLieHom (Q.adjoint (q (k,t)) x)) • _ = _
  rw [traceCharacter_invariant hτ,scalar_conjugation hτ q hq,
    mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,array_inverse]
  rfl

include hρ hτ hq in
theorem matrix_tangent
    (r : Q.group.Coord →ₐc[ℂ] H.group.Coord)
    (hr : ∀ k b, H.group.point k (r b) = Q.group.point (q (k,1)) b)
    (X : H.group.Lie) :
    L (Q.embedding (coordinateTangentMap r X)) = M.φ (H.embedding X) := by
  have h := differential_of_restriction hρ hτ q hq r hr X
  exact (arrayOf_columns L.toLieHom _).symm.trans
    ((congrArg arrayOf h).trans (arrayOf_columns M.φ _))

end ABPTV.ScalarCircle
end ClassicalFPP
