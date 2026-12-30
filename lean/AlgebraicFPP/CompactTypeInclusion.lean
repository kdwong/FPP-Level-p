import AlgebraicFPP.SimpleCompactNormalization

/-! Multiplicity one in a subrepresentation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]

namespace Representations

variable {X Y : Representations.{0} P}

/-- The multiplicity of a compact type in a subrepresentation is one
if the type occurs and its multiplicity in the ambient representation is one. -/
theorem occursOnce_of_inclusion (i : X ⟶ Y) (hi : Function.Injective (linearMap i))
    (τ : CompactType A) (ho : τ.Occurs X.coaction) (hm : τ.OccursOnce Y.coaction) :
    τ.OccursOnce X.coaction := by
  letI := τ.action
  letI := X.coaction
  letI := Y.coaction
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) X.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) Y.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a,ha⟩ := ho
  let f := toComoduleHom (morphism_intertwines i)
  have hn : a ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
  have hb : f.comp a ≠ 0 := by
    intro h
    apply ha
    apply LinearMap.ext
    intro t
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    change f.comp a t = 0
    rw [h,TauCeti.Comodule.Hom.zero_apply]
  apply (finrank_eq_one_iff_of_nonzero' a hn).mpr
  intro j
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (f.comp a) hb).mp hm (f.comp j)
  refine ⟨c,DFunLike.ext _ _ fun t ↦ hi ?_⟩
  change linearMap i (c • a t) = linearMap i (j t)
  rw [map_smul]
  exact DFunLike.congr_fun hc t

end Representations

end ClassicalFPP
