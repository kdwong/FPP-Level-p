import AlgebraicFPP.AdjointSplitting

/-! Transport of compact stable complements to Lie algebra summands. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
variable {g k : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ

variable {h l : Type} [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]

/-- The image of the compact subalgebra in a split quotient still acts
completely reducibly on the enveloping algebra of the quotient. -/
theorem AdjointSplits.project {j : k →ₗ⁅ℂ⁆ g} (hs : AdjointSplits j)
    (e : g →ₗ⁅ℂ⁆ h) (d : h →ₗ⁅ℂ⁆ g) (hd : ∀ X, e (d X) = X)
    (f : l →ₗ⁅ℂ⁆ h)
    (hf : ∀ y, y ∈ f.range ↔ ∃ x, e (j x) = y) :
    AdjointSplits f := by
  let E := L₀ ((i₀).comp e)
  let D := L₀ ((i₀).comp d)
  let L := E.toLinearMap
  have hs' : Function.Surjective L := by
    have hid : E.comp D = AlgHom.id ℂ _ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      change E (D (i₀ X)) = i₀ X
      simp only [D,E,lift_ι_apply,LieHom.comp_apply,hd]
    exact fun a ↦ ⟨D a,DFunLike.congr_fun hid a⟩
  have he (x : k) (a : U) : L ⁅(i₀ (j x) : U),a⁆ = ⁅i₀ (e (j x)),L a⁆ := by
    change E ⁅(i₀ (j x) : U),a⁆ = ⁅i₀ (e (j x)),E a⁆
    simp only [Ring.lie_def,map_sub,map_mul,E,lift_ι_apply,LieHom.comp_apply]
  intro S hS
  obtain ⟨T,hT,hT'⟩ := hs (S.comap L) (by
    intro x a ha
    rw [Submodule.mem_comap,he]
    obtain ⟨y,hy⟩ := (hf (e (j x))).mpr ⟨_,rfl⟩
    change f y = e (j x) at hy
    rw [← hy]
    exact hS y _ ha)
  refine ⟨T.map L,⟨disjoint_iff.mpr ?_,codisjoint_iff.mpr ?_⟩,?_⟩
  · apply eq_bot_iff.mpr
    rintro _ ⟨ha,a,ht,rfl⟩
    have hm : a ∈ S.comap L ⊓ T := ⟨ha,ht⟩
    rw [hT.inf_eq_bot,Submodule.mem_bot] at hm
    rw [hm,map_zero]
    exact (⊥ : Submodule ℂ _).zero_mem
  · apply top_unique
    intro z _
    obtain ⟨a,ha⟩ := hs' z
    have hu : a ∈ S.comap L ⊔ T := by rw [hT.sup_eq_top]; trivial
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hu
    exact Submodule.mem_sup.mpr ⟨L b,hb,L c,⟨c,hc,rfl⟩,(map_add L b c).symm.trans ha⟩
  rintro y _ ⟨a,ha,rfl⟩
  obtain ⟨x,hx⟩ := (hf (f y)).mp ⟨y,rfl⟩
  exact ⟨_,hT' x a ha,(he x a).trans (by rw [hx])⟩

/-- The splitting property depends only on the embedded compact Lie
algebra and is independent of the choice of its coordinates. -/
theorem AdjointSplits.transport {j : k →ₗ⁅ℂ⁆ g} (hs : AdjointSplits j)
    (e : g ≃ₗ⁅ℂ⁆ h) (f : l →ₗ⁅ℂ⁆ h)
    (hf : ∀ y, y ∈ f.range ↔ ∃ x, e (j x) = y) :
    AdjointSplits f := by
  exact hs.project e.toLieHom e.symm.toLieHom e.apply_symm_apply f hf

end ABPTV

end ClassicalFPP
