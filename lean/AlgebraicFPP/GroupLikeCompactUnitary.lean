import AlgebraicFPP.CompactRealization
import AlgebraicFPP.CharacterUnitaryDifferential
import AlgebraicFPP.SphericalOpposite
import ClassicalFPP.ComplexPointHom

/-! Unitarity of arbitrary rational characters on the compact real group. -/
noncomputable section
open WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV.CompactRealization
open RationalComodule CompactMultiplicity
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
  (γ : CoordinateConjugation (ℂ ⊗[ℝ] A))
  (hp : ∀ k, γ.point (K.complexPoints k) = K.complexPoints k)
local notation "B" => ℂ ⊗[ℝ] A

include hp in
/-- An algebraic character of a compact real form has absolute
value one. This also holds on a disconnected real group. -/
theorem groupLike_unitary (η : GroupLike ℂ (ℂ ⊗[ℝ] A)) :
    γ.equiv (η:B) * (η:B) = 1 := by
  obtain ⟨Λ,_,_,_,hr,hpos⟩ := exists_biinvariant_positive γ K.complexPoints
    K.regular K.separating hp
  let a := γ.equiv (η:B) * (η:B)
  have hn : (η:B) ≠ 0 := by
    intro h
    have h₁ := η.isGroupLikeElem_val.counit_eq_one
    rw [h,map_zero] at h₁
    exact zero_ne_one h₁
  have hu : Λ a ≠ 0 := fun he ↦ by
    have h : 0 < (Λ a).re := hpos _ hn
    rw [he,Complex.zero_re] at h
    exact lt_irrefl _ h
  have hm (p q : WithConv ((B) →ₐ[ℂ] ℂ)) :
      (p*q).ofConv (η:B) = p.ofConv (η:B) * q.ofConv (η:B) :=
    congrArg Units.val (map_mul (evaluateGroupLike η) p q)
  have hs (p : WithConv ((B) →ₐ[ℂ] ℂ)) :
      p.ofConv (γ.equiv (η:B)) = conj ((γ.point p).ofConv (η:B)) := by
    rw [γ.point_apply,Complex.conj_conj]
  apply K.algebraicPoints
  intro p
  let k := toConv p
  have he : atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ (B) (B)) a = p a • a := by
    apply K.algebraicPoints
    intro q
    rw [regular_eval_atPoint,map_smul,smul_eq_mul]
    unfold a
    rw [map_mul,map_mul,map_mul,hs,hs,hs,γ.point_mul,hm,hm,map_mul]
    ring
  have h := hr k a
  rw [he,map_smul,smul_eq_mul] at h
  rw [map_one]
  exact mul_right_cancel₀ hu (h.trans (one_mul _).symm)

include hp in
theorem groupLike_skew (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    conj (tangentFunctional (B) (γ.tangent D) (η:B)) + tangentFunctional (B) D (η:B) = 0 :=
  CharacterCoefficient.skew_differential γ η (K.groupLike_unitary γ hp η) D

end ABPTV.CompactRealization

end ClassicalFPP
