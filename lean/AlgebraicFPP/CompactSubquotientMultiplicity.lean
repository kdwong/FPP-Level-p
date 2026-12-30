import AlgebraicFPP.SimpleCompactNormalization
import SharedGK.Subquotients.Subquotients
import SharedGK.Subquotients.SubquotientCriterion

/-! Multiplicity one on a subquotient of an arbitrary representation of the pair. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {L M : Representations.{0} P} {μ : CompactType A}

private local instance compactSubquotientHomAddCommGroup {B V W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ B V] [TauCeti.Comodule ℂ B W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B V W) := Module.addCommMonoidToAddCommGroup ℂ

private theorem line_subquotient {U V W : Type}
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    (i : U →ₗ[ℂ] V) (q : U →ₗ[ℂ] W) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hV : Module.finrank ℂ V = 1)
    (hW : ∃ w : W, w ≠ 0) : Module.finrank ℂ W = 1 := by
  letI : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ V := .of_finrank_eq_succ hV
  letI : FiniteDimensional ℂ U := FiniteDimensional.of_injective i hi
  letI : FiniteDimensional ℂ W := Module.Finite.of_surjective q hq
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_surjective hq).trans
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (le_of_eq hV)))
    (Module.finrank_pos_iff_exists_ne_zero.mpr hW)

/-- If a compact type occurs once, it occurs once in each
subquotient in which it occurs. -/
theorem CompactType.OccursOnce.of_subquotient
    (hm : μ.OccursOnce M.coaction) (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hs : GK.IsSubquotient L M) (ho : μ.Occurs L.coaction) :
    μ.OccursOnce L.coaction := by
  obtain ⟨S,i,q,hi,hq⟩ := hs
  letI := μ.action
  letI := L.coaction
  letI := M.coaction
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) S.V := Representations.coaction (P := P) S
  have h1 : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) M.V) = 1 := hm
  let i₀ := toComoduleHom (morphism_intertwines (P := P) i)
  let q₀ := toComoduleHom (morphism_intertwines (P := P) q)
  have fi := postcompose_injective (U := Fin μ.dim → ℂ) i₀ (GK.injective i)
  have fq := postcompose_surjective (U := Fin μ.dim → ℂ) hred q₀ (GK.surjective q)
  obtain ⟨f,hf⟩ := ho
  exact line_subquotient (postcompose (U := Fin μ.dim → ℂ) i₀)
    (postcompose (U := Fin μ.dim → ℂ) q₀) fi fq h1 ⟨f,fun h ↦ hf (by rw [h]; rfl)⟩

end ClassicalFPP
