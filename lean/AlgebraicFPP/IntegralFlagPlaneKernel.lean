import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneRotation
import AlgebraicFPP.IntegralFlagSimpleImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! A kernel on a finite compact restriction would contain a simple constituent. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)


namespace SignedDiscrete

variable {m k : ℕ} {hk : 2 ≤ k}

variable {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {τ : Representation ℂ planeCompactGroup U}

theorem image_kernel {x t : ℂ} (A : Module.End ℂ (space m k hk))
    (hA : Normalized m k hk x t A) (hd : x - t + ((k : ℂ) + 1) / 2 ≠ 0)
    (hn : x - t - ((k : ℂ) + 1) / 2 ≠ 0)
    (p : τ.IntertwiningMap (compact m k hk)) (b : ℝ)
    (hl : ∀ l : ℕ, ∀ v ∈ LinearMap.range p.toLinearMap, v ≠ 0 →
      (compact m k hk) (planeCircleRotation b) v =
        ((Real.cos b : ℂ) + Complex.I * Real.sin b) ^ l • v → l ≤ k+1)
    (hp : ∀ x, A (p x) = 0) : p = 0 := by
  by_contra he
  obtain ⟨S,hS,hs⟩ := atom_in_image (G := planeCompactGroup) (U := U)
    (V := space m k hk) (π := compact m k hk) (τ := τ) p he
  letI : AddCommGroup S.toSubmodule :=
    { (Submodule.addCommGroup (R := ℂ) (M := ↥(space m k hk)) S.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid S.toSubmodule }
  let f := SectionSix.inclusion (V := space m k hk) (ρ := compact m k hk) S
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext h
  letI := hS
  have hf : f ≠ 0 := by
    intro heq
    apply ((SectionFive.subrepresentation_irreducible_iff_isAtom (V := space m k hk) (compact m k hk) S).mp hS).1
    apply bot_unique
    intro y hy
    exact show f ⟨y,hy⟩ = 0 from DFunLike.congr_fun heq _
  have hsm := (planeOriginalSpecialOrthogonalInduction_smooth (fibre m k hk)).of_injective
    (W := space m k hk) (V := ↥S.toSubmodule) (ρ := S.toRepresentation) (σ := compact m k hk) f hinj
  obtain ⟨hfin,hτ⟩ := hsm.finite_smooth_of_irreducible (V := ↥S.toSubmodule) (ρ := S.toRepresentation)
  letI : Module.Finite ℂ S.toSubmodule := hfin
  obtain ⟨l,heq,v,hv,hrot⟩ := rotation (m := m) (k := k) (hk := hk) (U := ↥S.toSubmodule) S.toRepresentation hτ f hf b
  have hle := hl l (f v) (hs v.property) (fun h ↦ hv (hinj (h.trans (map_zero f).symm)))
    (by rw [← f.isIntertwining,hrot,map_smul])
  apply nonzero (m := m) (k := k) (hk := hk) (U := ↥S.toSubmodule) S.toRepresentation hτ A hA hd hn (by omega) f hf
  apply LinearMap.ext
  intro z
  obtain ⟨w,hw⟩ := hs z.property
  change A z.val = 0
  rw [← hw]
  exact hp _

#print axioms image_kernel
end SignedDiscrete
end ClassicalFPP.SectionFour.RealPlane
