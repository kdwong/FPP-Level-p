import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTorusQuotient
import AlgebraicFPP.SpinTorusAxes
import AlgebraicFPP.RealCentralInvolution

/-! A simultaneous rotation on two planes has integral period. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open RationalComodule WithConv
variable {I J : Type} (p q : J → I)
local notation "T" => DiagonalLaurentCoordinate I
local notation "S" => DiagonalLaurentCoordinate J

def pairPlanes : (T) →ₐc[ℂ] (S) :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (restrictExponents p + restrictExponents q)

theorem pairPlanes_monomial (u : I → ℤ) :
    pairPlanes p q (diagonalLaurentMonomial u) =
      diagonalLaurentMonomial (fun i ↦ u (p i) + u (q i)) :=
  AddMonoidAlgebra.mapDomainBialgHom_single (R := ℂ)
    (restrictExponents p + restrictExponents q) u 1

theorem pairPlanes_tangent (i : J) :
    coordinateTangentMap (pairPlanes p q) (diagonalLaurentTangent i) =
      diagonalLaurentTangent (p i) + diagonalLaurentTangent (q i) := by
  apply tangentFunctional_injective
  have h (D E : AlgebraicGroupLieAlgebra ℂ (T)) : tangentFunctional (T) (D + E) =
      tangentFunctional (T) D + tangentFunctional (T) E := by
    apply LinearMap.ext
    intro a
    exact map_add (Coalgebra.counit (R := ℂ)) (D.val a) (E.val a)
  rw [coordinateTangentMap_functional,h,diagonalLaurentTangent_functional,
    diagonalLaurentTangent_functional,diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single u z =>
    have e : (AddMonoidAlgebra.single u z : T) = z • diagonalLaurentMonomial u :=
      by simp [AddMonoidAlgebra.smul_single]
    rw [e,map_smul,map_smul]
    congr 1
    change diagonalLaurentExponent i (pairPlanes p q (diagonalLaurentMonomial u)) =
      diagonalLaurentExponent (p i) (diagonalLaurentMonomial u) +
      diagonalLaurentExponent (q i) (diagonalLaurentMonomial u)
    simp only [pairPlanes_monomial,diagonalLaurentExponent_monomial,Int.cast_add]

theorem pairPlanes_half (i : J) :
    toConv ((halfTurn i).comp (pairPlanes p q).toAlgHom) =
      toConv (halfTurn (p i)) * toConv (halfTurn (q i)) := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single u z =>
    have e : (AddMonoidAlgebra.single u z : T) = z • diagonalLaurentMonomial u :=
      by simp [AddMonoidAlgebra.smul_single]
    rw [e,map_smul,map_smul]
    congr 1
    have hg := AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) u
    rw [AlgHom.convMul_apply,hg.comul_eq_tmul_self,Algebra.TensorProduct.lift_tmul]
    change halfTurn i (pairPlanes p q (diagonalLaurentMonomial u)) = _
    rw [pairPlanes_monomial,halfTurn_monomial,halfTurn_monomial,halfTurn_monomial,
      zpow_add₀ (by simp)]

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]

theorem paired_rotation (s : A →ₐc[ℂ] (T))
    (h : ∀ i, (halfTurn (p i)).comp s.toAlgHom = (halfTurn (q i)).comp s.toAlgHom)
    (D : I → AlgebraicGroupLieAlgebra ℂ A)
    (ht : ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) = (2:ℂ) • D i) :
    ∃ r : A →ₐc[ℂ] (S), ∀ i, coordinateTangentMap r (diagonalLaurentTangent i) =
      D (p i) + D (q i) := by
  let t := (pairPlanes p q).comp s
  have hk (i : J) : (halfTurn i).comp t.toAlgHom = Bialgebra.counitAlgHom ℂ A := by
    let f := pointPullback (F := ℂ) s
    change WithConv.ofConv (f (toConv ((halfTurn i).comp (pairPlanes p q).toAlgHom))) = _
    rw [pairPlanes_half,map_mul,show f (toConv (halfTurn (p i))) = f (toConv (halfTurn (q i)))
      from congrArg toConv (h i),←map_mul,halfTurn_square,map_one]
    rfl
  obtain ⟨r,hr⟩ := bialgebra_factorization t (torusSquare J) (torusSquare_injective J)
    (range_torusSquare t hk)
  refine ⟨r,fun i ↦ ?_⟩
  have e := congrArg (fun u ↦ coordinateTangentMap u (diagonalLaurentTangent i)) hr
  dsimp only [t] at e
  rw [coordinateTangentMap_comp,LieHom.comp_apply,torusSquare_tangent,map_smul,
    coordinateTangentMap_comp,LieHom.comp_apply,pairPlanes_tangent,map_add,ht,ht,
    ←smul_add] at e
  exact smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0) e

#print axioms paired_rotation
end ClassicalFPP.SectionSeven
