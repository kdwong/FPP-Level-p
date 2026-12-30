import AlgebraicFPP.TranslatedDifferential
import AlgebraicFPP.InfinitesimalTranslation

/-! Rationality and unitarity of the scalar character comparing two simple compact types. -/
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

attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti.Comodule SectionFour
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "Bₐ" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (Bₐ)
variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

abbrev compactAction (τ : CompactType A) : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (Fin τ.dim → ℂ) :=
  letI := τ.action
  lieAction (B := Bₐ) (Fin τ.dim → ℂ)

include R hc in
theorem translated_of_equiv (γ : PairConjugation P) (ℓ : g →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ x, ℓ (γ.lie x) = -conj (ℓ x))
    (δ τ : CompactType A)
    (e : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin τ.dim → ℂ))
    (he : ∀ D v, e (shiftedAction (compactAction δ) (ℓ.comp P.inclusion) D v) =
      compactAction τ D (e v))
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : RationalRepresentation A V)
    (ho : τ.Occurs d) :
    ∃ χ : PairCharacter P, χ.differential = ℓ ∧ χ.IsUnitary γ ∧
      (δ.translated χ.value).Occurs d := by
  letI := δ.action
  letI := τ.action
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨w,hw⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  obtain ⟨z,hz⟩ := character_of_intertwiner R.separates hc e.toLinearMap
    ⟨w,fun h ↦ hw (e.injective (h.trans (map_zero e).symm))⟩
    (fun D ↦ ℓ (P.inclusion D)) (by
      intro D v
      have h := he D v
      rw [shiftedAction_apply,map_add,map_smul] at h
      exact sub_eq_iff_eq_add'.mpr h.symm)
  let χ : PairCharacter P :=
    ⟨z,ℓ,character_adjoint (P := P) hc ℓ,fun D ↦ (hz D).symm⟩
  refine ⟨χ,rfl,character_unitary hc χ γ hℓ,?_⟩
  have hd (D : 𝔨) (v : Fin δ.dim → ℂ) :
      compactAction (δ.translated z) D v =
        shiftedAction (compactAction δ) (ℓ.comp P.inclusion) D v := by
    refine (differential_twist z D v).trans ?_
    rw [hz]
    rfl
  letI := d
  obtain ⟨f,hf⟩ := ho
  letI := (δ.translated z).action
  let T : Hom ℂ (Bₐ) (Fin δ.dim → ℂ) (Fin τ.dim → ℂ) :=
    ⟨e.toLinearMap,colinear_of_lieIntertwining_of_connected R.separates hc e.toLinearMap
      (fun D v ↦ (congrArg e (hd D v)).trans (he D v))⟩
  refine ⟨f.comp T,fun h ↦ hf ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := e.surjective v
  exact LinearMap.congr_fun h x

end ClassicalFPP.CompactFactor
