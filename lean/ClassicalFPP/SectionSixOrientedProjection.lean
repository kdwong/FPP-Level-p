import ClassicalFPP.SectionSixGeneratedProjection
import ClassicalFPP.SectionSixAxisPairs
import ClassicalFPP.SectionSixColumnSemisimple
import ClassicalFPP.SectionSixOccurrence

/-! Extraction of an oriented tensor seen by a given compact constituent. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

open Representation
variable {ι : Type} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

/-- Some generator projects nontrivially onto any given irreducible
constituent of its compact span. -/
theorem constituent_on_generator [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (v : ι → V) (ho : Occurs (V := ↥(generated ρ v).toSubmodule) τ (generated ρ v).toRepresentation) :
    ∃ F : ρ.IntertwiningMap τ, ∃ i, F (v i) ≠ 0 := by
  let S := generated ρ v
  obtain ⟨f, hf⟩ := ho
  let j := (inclusion S).comp f
  have hinj : Function.Injective j := by
    have h := (IsIrreducible.injective_or_eq_zero (V := W) (W := ↥S.toSubmodule)
      (ρ := τ) (σ := S.toRepresentation) f).resolve_right hf
    exact fun _ _ he ↦ h (Subtype.ext he)
  obtain ⟨F, hF⟩ := project_to_component (IntertwiningMap.id ρ) j hinj
  refine ⟨F, ?_⟩
  by_contra! hz
  have hle : S ≤ F.ker := (generated_le ρ v F.ker).mpr hz
  apply hf
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have he : F (j x) = 0 := hle (f x).property
  have hx : x = 0 := (hF _ _ (rfl : IntertwiningMap.id ρ (j x) = j x)).symm.trans he
  rw [hx, map_zero, map_zero]

/-- A nonzero projection on the changed column can be witnessed by a
single signed choice of mutually orthogonal axes. -/
theorem oriented_projection {f n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (B : U →ₗ[ℂ] (⋀[ℂ]^n (Fin f → ℂ)) →ₗ[ℂ] V)
    (S : Subrepresentation ρ)
    (he : S = generated ρ (fun p : U × (⋀[ℂ]^n (Fin f → ℂ)) ↦ B p.1 p.2))
    (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation) :
    ∃ (F : ρ.IntertwiningMap τ) (P : AxisPairs f n) (s : Fin n → Bool),
      ∃ x : U, F (B x (exteriorPower.ιMulti ℂ n (P.vectors s))) ≠ 0 := by
  subst S
  obtain ⟨F, ⟨x, u⟩, h⟩ := constituent_on_generator (ρ := ρ) (τ := τ) _ ho
  let L := F.toLinearMap.comp (B x)
  have hn : L ≠ 0 := fun he ↦ h (LinearMap.congr_fun he u)
  obtain ⟨P, s, hs⟩ := AxisPairs.exists_signed L hn
  exact ⟨F, P, s, x, hs⟩

namespace IntegralDatum

/-- The tensor is separately linear in the large defining vector and
the wedge of the new real axes. -/
def jointTensor (R : IntegralDatum) (n : ℕ) :
    R.LargeSpace →ₗ[ℂ] (⋀[ℂ]^n (Fin R.f → ℂ)) →ₗ[ℂ] R.LargeSpace ⊗[ℂ] R.ColumnSpace n :=
  (LinearMap.llcomp ℂ _ _ _).flip (R.filledTensor R.furtherPlanes n) ∘ₗ
    TensorProduct.mk ℂ R.LargeSpace (R.ColumnSpace n)

theorem jointTensor_apply (R : IntegralDatum) (n : ℕ) (x : R.LargeSpace)
    (v : ⋀[ℂ]^n (Fin R.f → ℂ)) :
    R.jointTensor n x v = x ⊗ₜ[ℂ] R.filledTensor R.furtherPlanes n v := rfl

end IntegralDatum
end ClassicalFPP.SectionSix
