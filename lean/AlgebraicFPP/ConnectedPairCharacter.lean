import AlgebraicFPP.ConnectedRealDifferential
import SharedGK.CharacterTwists.CharacterData
import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.SectionFourCharacterTwistForms

/-! On a connected pair a compatible Lie character determines both adjoint invariance and, in the skew case, unitarity. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [R : P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)

include hc R in
theorem character_adjoint (ℓ : g →ₗ⁅ℂ⁆ ℂ) (x : g) :
    ℓ.toLinearMap.rTensor B (P.adjoint.coact x) = ℓ x ⊗ₜ[ℂ] (1 : B) := by
  letI := P.adjoint
  letI := TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := ℂ)
  have h := colinear_of_lieIntertwining_of_connected R.separates hc ℓ.toLinearMap (by
    intro D y
    change ℓ (coactComponent (tangentFunctional B D) y) =
      LinearMap.tensorComponent (tangentFunctional B D) (ℓ y ⊗ₜ[ℂ] (1 : B))
    have h₁ : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      simp
    rw [R.adjoint_differential,ℓ.map_lie,Ring.lie_def,mul_comm,sub_self,
      LinearMap.tensorComponent_tmul,h₁,zero_smul])
  exact LinearMap.congr_fun h x

theorem groupLike_derivation (z : GroupLike ℂ B) (D : 𝔨) :
    D.val (z : B) = tangentFunctional B D (z : B) • (z : B) := by
  have h : LinearMap.tensorComponent (tangentFunctional B D) (Coalgebra.comul (z : B)) =
      D.val (z : B) := congrArg (fun E : Derivation ℂ B B ↦ E (z : B))
    (extend_evaluateDerivationAtIdentity ℂ B D.val D.property)
  rw [z.isGroupLikeElem_val.comul_eq_tmul_self,LinearMap.tensorComponent_tmul] at h
  exact h.symm

include hc R in
theorem character_unitary (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : ∀ x, χ.differential (γ.lie x) = -conj (χ.differential x)) :
    χ.IsUnitary γ := by
  let a : B := χ.value
  let σ := γ.coordinate
  let b := σ.equiv a * a - 1
  have hb : Coalgebra.counit (R := ℂ) b = 0 := by
    have hz : Coalgebra.counit (R := ℂ) a = 1 := χ.value.isGroupLikeElem_val.counit_eq_one
    have h₁ : Coalgebra.counit (R := ℂ) (1 : B) = 1 := map_one (Bialgebra.counitAlgHom ℂ B)
    unfold b
    rw [map_sub,Bialgebra.counit_mul,σ.counit,hz,map_one,h₁,mul_one,sub_self]
  have hd (D : 𝔨) : D.val b = 0 := by
    have ht : tangentFunctional B (σ.tangent D) a = -conj (tangentFunctional B D a) := by
      simpa only [γ.inclusion,χ.tangent] using hχ (P.inclusion D)
    have ha (E : 𝔨) : E.val a = tangentFunctional B E a • a := groupLike_derivation χ.value E
    unfold b
    rw [map_sub,D.val.map_one_eq_zero,sub_zero,D.val.leibniz,conjugation_derivation σ,
      ha,ha,ht,map_smulₛₗ]
    simp only [starRingEnd_apply,star_neg,star_star,smul_eq_mul,neg_mul]
    rw [neg_smul,mul_neg,mul_smul_comm,mul_smul_comm,mul_comm (σ.equiv a) a,
      add_neg_cancel]
  have he : b = 0 := by
    refine (one_smul ℂ b).symm.trans (zero_of_invariant_derivations R.separates hc
      (fun z : ℂ ↦ z • b) ?_ ?_ 1)
    · intro z
      rw [map_smul,hb,smul_zero]
    intro D z
    refine ⟨0,?_⟩
    change (0 : ℂ) • b = D.val (z • b)
    rw [zero_smul,show D.val (z • b) = z • D.val b from D.val.toLinearMap.map_smul z b,
      hd,smul_zero]
  refine ⟨hχ,fun p ↦ ?_⟩
  rw [γ.coordinate.point_apply,Complex.conj_conj,← map_mul]
  exact (congrArg p.ofConv (sub_eq_zero.mp he)).trans (map_one p.ofConv)

end ClassicalFPP.CompactFactor
