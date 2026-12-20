import ClassicalFPP.SectionFourPlaneSignedFibre
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential

/-!
# Compact multiplicities under scalar character twists

A scalar character twist preserves irreducibility of a compact
representation. Twisting both source and target by the same character
identifies their intertwining spaces. Consequently, if the character
and its inverse are smooth, a scalar twist preserves admissibility.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Irreducibility is preserved by a scalar character twist. -/
theorem scalarCharacterTwist_irreducible
    (χ : K →* ℂˣ) (ρ : Representation ℂ K V)
    [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (scalarCharacterTwist χ ρ) := by
  let e : Subrepresentation (scalarCharacterTwist χ ρ) ≃o Subrepresentation ρ := {
    toFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦ by
      have h := S.toSubmodule.smul_mem (↑((χ k)⁻¹) : ℂ) (S.apply_mem_toSubmodule k hv)
      change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k v) ∈ S.toSubmodule at h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
    invFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦
      S.toSubmodule.smul_mem (χ k : ℂ) (S.apply_mem_toSubmodule k hv)⟩
    left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

/-- Twisting source and target preserves the intertwining condition. -/
theorem scalarCharacterTwist_intertwines (χ : K →* ℂˣ)
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W) (f : V →ₗ[ℂ] W) :
    (∀ k, f.comp (scalarCharacterTwist χ ρ k) =
      (scalarCharacterTwist χ τ k).comp f) ↔
      ∀ k, f.comp (ρ k) = (τ k).comp f := by
  constructor
  · intro hf k
    ext v
    have h := LinearMap.congr_fun (hf k) v
    change f ((χ k : ℂ) • ρ k v) = (χ k : ℂ) • τ k (f v) at h
    rw [map_smul] at h
    exact (smul_right_injective W (Units.ne_zero (χ k))) h
  · intro hf k
    ext v
    change f ((χ k : ℂ) • ρ k v) = (χ k : ℂ) • τ k (f v)
    rw [map_smul]
    exact congrArg ((χ k : ℂ) • ·) (LinearMap.congr_fun (hf k) v)

/-- The corresponding complex-linear equivalence of intertwining spaces. -/
def scalarCharacterTwist_intertwiningEquiv (χ : K →* ℂˣ)
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W) :
    ρ.IntertwiningMap τ ≃ₗ[ℂ]
      (scalarCharacterTwist χ ρ).IntertwiningMap (scalarCharacterTwist χ τ) where
  toFun f := ⟨f.toLinearMap,
    (scalarCharacterTwist_intertwines χ ρ τ _).mpr f.isIntertwining'⟩
  invFun f := ⟨f.toLinearMap,
    (scalarCharacterTwist_intertwines χ ρ τ _).mp f.isIntertwining'⟩
  left_inv f := by ext v; rfl
  right_inv f := by ext v; rfl
  map_add' f g := by ext v; rfl
  map_smul' a f := by ext v; rfl

/-- Opposite character twists cancel. -/
theorem scalarCharacterTwist_inv (χ : K →* ℂˣ)
    (ρ : Representation ℂ K V) :
    scalarCharacterTwist χ (scalarCharacterTwist χ⁻¹ ρ) = ρ := by
  ext k v
  change (χ k : ℂ) • ((↑((χ k)⁻¹) : ℂ) • ρ k v) = ρ k v
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K]

/-- A twist preserves finite compact multiplicities when the inverse
character is smooth. -/
theorem isAdmissible_scalarCharacterTwist
    (χ : K →* ℂˣ)
    (hχinv : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k => ((χ⁻¹) k : ℂ)))
    (ρ : Representation ℂ K V)
    (hρ : IsAdmissible (I := I) ρ) :
    IsAdmissible (I := I) (scalarCharacterTwist χ ρ) := by
  intro τ hτ hτirr
  let τ' : FDRep ℂ K := FDRep.of (scalarCharacterTwist χ⁻¹ τ.ρ)
  have hτ'smooth : IsSmoothFiniteRepresentation (I := I)
      (inferInstance : Module.Finite ℂ τ') τ'.ρ :=
    isSmoothFiniteRepresentation_scalarCharacterTwist χ⁻¹ hχinv _ τ.ρ hτ
  have hτ'irr : Representation.IsIrreducible τ'.ρ :=
    scalarCharacterTwist_irreducible χ⁻¹ τ.ρ
  have hfinite := hρ τ' hτ'smooth hτ'irr
  let e := scalarCharacterTwist_intertwiningEquiv χ τ'.ρ ρ
  have he : scalarCharacterTwist χ τ'.ρ = τ.ρ :=
    scalarCharacterTwist_inv χ τ.ρ
  rw [he] at e
  let _ : Module.Finite ℂ (Representation.IntertwiningMap τ'.ρ ρ) := hfinite
  exact Module.Finite.equiv e

end Langlands.RealCoveringGroups
