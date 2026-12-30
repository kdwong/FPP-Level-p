import ClassicalFPP.SectionTenTensorCenter
import ClassicalFPP.SectionTenEnvelopingFactors

/-! The enveloping centre of a direct sum. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] (E : N ≃ₗ⁅ℂ⁆ (L × M))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "mapE" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "i₁" => (Algebra.TensorProduct.includeLeft : U L →ₐ[ℂ] U L ⊗[ℂ] U M)
local notation "i₂" => (Algebra.TensorProduct.includeRight : U M →ₐ[ℂ] U L ⊗[ℂ] U M)


local notation "C₁" => centerInclusion (firstInclusion E) (first_spans E)
local notation "C₂" => centerInclusion (secondInclusion E) (second_spans E)

private def centerMultiply : Z (U L) ⊗[ℂ] Z (U M) →ₐ[ℂ] Z (U N) :=
  Algebra.TensorProduct.lift (C₁) (C₂) (fun x y ↦ by
    apply Subtype.ext
    exact Subalgebra.mem_center_iff.mp ((C₂) y).property ((C₁) x).val)

private theorem centerMultiply_val (x : Z (U L) ⊗[ℂ] Z (U M)) :
    (centerMultiply E x).val = envelopingFactors E ((Algebra.TensorProduct.map (Z (U L)).val (Z (U M)).val) x) := by
  have he : (Z (U N)).val.comp (centerMultiply E) =
      (envelopingFactors E).toAlgHom.comp (Algebra.TensorProduct.map (Z (U L)).val (Z (U M)).val) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change ((C₁) a * (C₂) b).val = envelopingFactors E (a.val ⊗ₜ[ℂ] b.val)
    rw [envelopingFactors_tmul]
    rfl
  exact DFunLike.congr_fun he x

/-- The two commuting inclusions identify the tensor product of
enveloping centres with the enveloping centre of the sum. -/
def centerFactors : Z (U L) ⊗[ℂ] Z (U M) ≃ₐ[ℂ] Z (U N) := by
  apply AlgEquiv.ofBijective (centerMultiply E)
  constructor
  · intro x y he
    apply tensor_center_injective (U L) (U M)
    apply (envelopingFactors E).injective
    rw [← centerMultiply_val,← centerMultiply_val,he]
  intro z
  let y := (envelopingFactors E).symm z.val
  have hy : y ∈ Z (U L ⊗[ℂ] U M) := by
    apply Subalgebra.mem_center_iff.mpr
    intro v
    apply (envelopingFactors E).injective
    rw [map_mul,map_mul,show envelopingFactors E y = z.val from
      (envelopingFactors E).apply_symm_apply _]
    exact Subalgebra.mem_center_iff.mp z.property _
  obtain ⟨u,hu⟩ := tensor_center_lift (U L) (U M) y hy
  refine ⟨u,Subtype.ext ?_⟩
  rw [centerMultiply_val,hu]
  exact (envelopingFactors E).apply_symm_apply _

theorem centerFactors_tmul (a : Z (U L)) (b : Z (U M)) :
    centerFactors E (a ⊗ₜ[ℂ] b) = (C₁) a * (C₂) b := rfl

/-- Induction on central elements using pure products. -/
theorem center_induction {p : Z (U N) → Prop} (h₀ : p 0)
    (hadd : ∀ x y, p x → p y → p (x+y))
    (hmul : ∀ a b, p ((C₁) a * (C₂) b)) (z : Z (U N)) : p z := by
  obtain ⟨x,rfl⟩ := (centerFactors E).surjective z
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h₀
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul a b => exact hmul a b

end ClassicalFPP.SectionTen
