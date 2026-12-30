import SharedGK.RationalRepresentations.Reductivity
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalTangent

/-! A matrix coefficient supported on a prescribed simple compact type. -/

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

/-- Every nonzero map from a simple compact representation is injective. -/
theorem simple_hom_injective [TauCeti.Comodule ℂ B V] [TauCeti.Comodule ℂ B W]
    (hs : ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (f : Hom ℂ B V W) (hf : f.toLinearMap ≠ 0) :
    Function.Injective f.toLinearMap := by
  rcases hs (kernel f) with h | h
  · apply LinearMap.ker_eq_bot.mp
    simpa only [kernel_toSubmodule, TauCeti.Subcomodule.bot_toSubmodule] using
      congrArg TauCeti.Subcomodule.toSubmodule h
  · exact (hf (LinearMap.ker_eq_top.mp (by
      simpa only [kernel_toSubmodule, TauCeti.Subcomodule.top_toSubmodule] using
        congrArg TauCeti.Subcomodule.toSubmodule h))).elim

variable {P : GKCoordinates B g} [R : P.Presentation]

/-- The restriction to the compact group of a Harish–Chandra pair
admits an equivariant retraction onto every compact subrepresentation. -/
theorem compact_retraction (X : Representations P)
    (c : TauCeti.Comodule ℂ B V)
    (f : letI := c; letI := X.coaction; Hom ℂ B V X.V) (hf : Function.Injective f) :
    letI := c
    letI := X.coaction
    ∃ r : Hom ℂ B X.V V, ∀ v, r (f v) = v := by
  letI := c
  letI := X.coaction
  let π := R.action c
  let σ := R.action X.coaction
  let F := Representation.IntertwiningMap.equivLinearMapAsModule π σ
    (R.homEquiv c X.coaction f)
  letI : IsSemisimpleModule ℂ[R.K] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (ABPTV.semisimple R.pair.group R.pair.reductive (R.coaction X.coaction))
  obtain ⟨r,hr⟩ := IsSemisimpleModule.extension_property F
    (show Function.Injective F from hf) (LinearMap.id («R» := ℂ[R.K]) (M := π.asModule))
  exact ⟨(R.homEquiv X.coaction c).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ π).symm r),
    fun v ↦ LinearMap.congr_fun hr v⟩

/-- For an occurring simple type, there is a nonzero matrix
coefficient annihilated on both sides by the kernel of its differential. -/
theorem compact_coefficient (X : Representations P) (c : TauCeti.Comodule ℂ B V)
    (hs : letI := c; Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (ho : letI := c; letI := X.coaction; ∃ f : Hom ℂ B V X.V, f.toLinearMap ≠ 0) :
    letI := c
    ∃ (v : X.V) (p : X.V →ₗ[ℂ] V), p v ≠ 0 ∧
      ∀ T : AlgebraicGroupLieAlgebra ℂ B,
        (∀ z : V, coactComponent (tangentFunctional B T) z = 0) →
        X.action (P.inclusion T) v = 0 ∧
        ∀ w, p (X.action (P.inclusion T) w) = 0 := by
  letI := c
  letI := X.coaction
  letI : Nontrivial V := hs.1
  obtain ⟨f,hf⟩ := ho
  obtain ⟨r,hr⟩ := compact_retraction X c f (simple_hom_injective hs.2 f hf)
  obtain ⟨z,hz⟩ := exists_ne (0 : V)
  refine ⟨f z,r.toLinearMap,fun h ↦ hz ((hr z).symm.trans h),?_⟩
  intro T hT
  rw [X.differential]
  constructor
  · rw [differential_natural,hT]
    exact map_zero f.toLinearMap
  intro w
  exact (differential_natural T r w).symm.trans (hT (r w))

end ClassicalFPP.RationalComodule
