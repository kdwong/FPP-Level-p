import AlgebraicFPP.CompactOrbitDifferential
import AlgebraicFPP.CharacterSubmodule

/-! Separation of vectors by compact translates of a parabolic coefficient. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Suppose the inducing algebra and the compact algebra span the
ambient Lie algebra. If composition with a coefficient detects maps
of the pair, its compact translates separate all vectors. -/
theorem evaluation_translates_separate
    {h : Type} [LieRing h] [LieAlgebra ℂ h] (j : h →ₗ⁅ℂ⁆ g)
    (hspan : j.range.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (f : Z.V →ₗ[ℂ] V)
    (hf : ∀ X v, f v = 0 → f (Z.action (j X) v) = 0)
    (hd : ∀ (Y : Representations.{0} P) (i : Y ⟶ Z),
      (∀ v, f (GK.linear i v) = 0) → GK.linear i = 0)
    (z : Z.V) (hz : ∀ k, f (Z.compactAction k z) = 0) : z = 0 := by
  let T := LinearMap.ker (LinearMap.pi (fun k : R.K ↦ f.comp (Z.compactAction k)))
  have mem (v) : v ∈ T ↔ ∀ k, f (Z.compactAction k v) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have h₀ (v) (hv : v ∈ T) : f v = 0 := by
    have h := (mem v).mp hv 1
    rw [map_one] at h
    exact h
  have hk (k : R.K) (v) (hv : v ∈ T) : Z.compactAction k v ∈ T := by
    apply (mem _).mpr
    intro a
    simpa only [map_mul,Module.End.mul_apply] using (mem v).mp hv (a*k)
  have h₁ (X : g) (v) (hv : v ∈ T) : f (Z.action X v) = 0 := by
    have hx : X ∈ j.range.toSubmodule ⊔ P.inclusion.range.toSubmodule :=
      hspan.symm ▸ Submodule.mem_top
    obtain ⟨_,⟨x,rfl⟩,_,⟨D,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    change f (Z.action (j x + P.inclusion D) v) = 0
    rw [map_add,LinearMap.add_apply,map_add,hf x v (h₀ v hv),
      vanish_compact_tangent (Z := Z) f v ((mem v).mp hv) D,add_zero]
  have hg (X : g) (v) (hv : v ∈ T) : Z.lieAction X v ∈ T := by
    apply (mem _).mpr
    intro k
    rw [Z.isGK.2.1]
    exact h₁ _ _ (hk k v hv)
  let U : Subrepresentation Z.obj.ρ :=
    { toSubmodule := T
      apply_mem_toSubmodule := by
        intro m v hv
        rw [← Z.joint_eq]
        exact (stable (ρ := Z.compactAction) (σ := Z.lieAction) T hk hg).apply_mem_toSubmodule m hv }
  let Y : Representations.{0} P := GK.submodule (X := Z) U
  let i : Y ⟶ Z := GK.inclusion (X := Z) U
  have hi := hd Y i (fun y ↦ h₀ _ y.property)
  exact LinearMap.congr_fun hi (⟨z,(mem _).mpr hz⟩ : Y.V)

end Representations

end ClassicalFPP
