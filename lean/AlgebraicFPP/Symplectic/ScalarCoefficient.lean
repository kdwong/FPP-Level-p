import AlgebraicFPP.SimpleCoefficient

/-! A compact matrix coefficient with prescribed scalar actions on both sides. -/

noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct MonoidAlgebra
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {P : GKCoordinates B g} [R : P.Presentation]

theorem compact_scalar_coefficient (X : Representations P) (c : TauCeti.Comodule ℂ B V)
    (hs : letI := c; Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (ho : letI := c; letI := X.coaction; ∃ f : Hom ℂ B V X.V, f.toLinearMap ≠ 0) :
    letI := c
    ∃ (v : X.V) (p : X.V →ₗ[ℂ] V), p v ≠ 0 ∧
      ∀ (T : AlgebraicGroupLieAlgebra ℂ B) (a : ℂ),
        (∀ z : V, coactComponent (tangentFunctional B T) z = a • z) →
        X.action (P.inclusion T) v = a • v ∧
        ∀ w, p (X.action (P.inclusion T) w) = a • p w := by
  letI := c
  letI := X.coaction
  letI : Nontrivial V := hs.1
  obtain ⟨f,hf⟩ := ho
  obtain ⟨r,hr⟩ := compact_retraction X c f (simple_hom_injective hs.2 f hf)
  obtain ⟨z,hz⟩ := exists_ne (0 : V)
  refine ⟨f z,r.toLinearMap,fun h ↦ hz ((hr z).symm.trans h),?_⟩
  intro T a hT
  rw [X.differential]
  constructor
  · rw [differential_natural,hT]
    exact map_smul f.toLinearMap a z
  intro w
  exact (differential_natural T r w).symm.trans (hT (r w))

end ClassicalFPP.RationalComodule
