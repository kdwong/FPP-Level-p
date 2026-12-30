import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.SectionSixTensorForm

/-! The derivative of normalized induction on a compact isotypic space. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
open scoped ComplexConjugate
set_option quotPrecheck false
namespace CompactAction
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P} {S : Ray → Representations.{0} P}
  (C : CompactAction κ γ S) (δ : CompactType A)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => compactAt κ (S o)
local notation "σ" => typeAt κ δ
local notation "U" => isotypic (σ) (ρ)
local notation "ρU" => (isotypicSubrepresentation (σ) (ρ)).toRepresentation
local notation "AdK" => ((pointRepresentation P.adjoint).comp κ : Representation ℂ K (ℂ ⊗[ℝ] g₀))

/-- Infinitesimal action in the parameter direction on the entire
isotypic space, as a compact intertwiner. -/
def derivative : Representation.IntertwiningMap (Representation.tprod (AdK) (ρU)) (ρ) where
  toLinearMap := TensorProduct.lift (C.direction.compl₂ (U).subtype)
  isIntertwining' := by
    intro k
    apply TensorProduct.ext'
    intro x v
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.compl₂_apply]
    change C.π oneRay (atPoint (κ k).ofConv P.adjoint x) ((ρ) k v.val) -
        C.π o (atPoint (κ k).ofConv P.adjoint x) ((ρ) k v.val) =
      (ρ) k (C.π oneRay x v.val - C.π o x v.val)
    rw [map_sub, C.equivariant, C.equivariant]

theorem derivative_tmul (x : 𝔤) (v : U) :
    C.derivative δ (x ⊗ₜ[ℂ] v) = C.direction x v.val := rfl

theorem identity_action (x : 𝔤) (v : (S o).V) :
    C.ev (C.direction x v) = C.ζ x • C.ev v := by
  change C.ev (C.π oneRay x v - C.π o x v) = _
  rw [C.evaluation]
  simp

/-- Evaluation of the adjoint derivative on a compact coefficient
is the tensor of the split differential and that coefficient. -/
theorem derivative_pairing (f : Dual ℂ C.F) (d : 𝔤 ⊗[ℂ] (U)) :
    f (C.ev (C.derivative δ d)) =
      TensorProduct.dualDistrib ℂ 𝔤 (U) (C.ζ ⊗ₜ[ℂ] (f.comp (C.ev.comp (U).subtype))) d := by
  induction d using TensorProduct.induction_on with
  | zero =>
    change f (C.ev ((C.derivative δ).toLinearMap 0)) = _
    rw [map_zero, map_zero, map_zero, map_zero]
  | add d d' hd hd' => simp only [map_add, hd, hd']
  | tmul x v =>
    rw [derivative_tmul, C.identity_action, map_smul, smul_eq_mul,
      TensorProduct.dualDistrib_apply]
    rfl

/-- Expansion of the adjoint derivative. The factors can be normalized
independently, even in the presence of two signed Hodge constituents. -/
theorem derivative_adjoint {ι : Type} [Fintype ι] (a : ι → g₀) (b : ι → ℂ)
    (B : 𝔤 →ₗ⋆[ℂ] 𝔤 →ₗ[ℂ] ℂ) (H : (U) →ₗ⋆[ℂ] (U) →ₗ[ℂ] ℂ)
    (f : Dual ℂ C.F) (w : U)
    (ha : ∀ x, C.ζ x = ∑ i, conj (b i) * B ((1 : ℂ) ⊗ₜ[ℝ] a i) x)
    (hw : ∀ v : U, f (C.ev v.val) = H w v) (d : 𝔤 ⊗[ℂ] (U)) :
    f (C.ev (C.derivative δ d)) =
      productForm B H (∑ i, b i • (((1 : ℂ) ⊗ₜ[ℝ] a i) ⊗ₜ[ℂ] w)) d := by
  rw [C.derivative_pairing]
  exact productForm_adjoint B H (fun i ↦ (1 : ℂ) ⊗ₜ[ℝ] a i) w b _ _ ha hw d

end CompactAction
end ClassicalFPP.SectionSix
