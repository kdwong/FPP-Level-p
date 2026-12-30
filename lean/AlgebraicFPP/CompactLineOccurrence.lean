import SharedGK.Subquotients.Constituents

/-! Occurrence of a rational line is equivalent to existence of a nonzero eigenvector in the joint module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  (c : TauCeti.Comodule ℂ A T) (b : T ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ A)
  (hb : ∀ k v, b (R.action c k v) = R.point k (η:A) * b v)

include hb in
theorem eigenvector_of_contains (X : Representations.{0} P)
    (h : X.toJointRepresentation.ContainsType (R.action c)) :
    ∃ v : X.V, v ≠ 0 ∧ ∀ k, X.compactAction k v = R.point k (η:A) • v := by
  obtain ⟨f,hf⟩ := h
  have hz (w : T) : w = b w • b.symm 1 := by
    apply b.injective
    rw [map_smul,b.apply_symm_apply,smul_eq_mul,mul_one]
  refine ⟨f (b.symm 1),?_,?_⟩
  · intro he
    apply hf
    apply LinearMap.ext
    intro w
    change f w = 0
    calc
      _ = f (b w • b.symm 1) := congrArg f (hz w)
      _ = _ := by rw [map_smul,he,smul_zero]
  intro k
  have hk : R.action c k (b.symm 1) = R.point k (η:A) • b.symm 1 := by
    apply b.injective
    rw [hb,map_smul,smul_eq_mul]
  exact (f.isIntertwining _ _ k _).symm.trans ((congrArg f hk).trans (map_smul f _ _))

end ClassicalFPP.ABPTV
