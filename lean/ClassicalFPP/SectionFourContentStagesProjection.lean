import ClassicalFPP.SectionFourContentStagesRadical

/-! The genuine quotient direction from the fine parabolic to the relative parabolic. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem restricted_projection_kernel {A : Type*} [LieRing A] [LieAlgebra ℂ A]
    {S T L : LieSubalgebra ℂ A} {Q : LieSubalgebra ℂ L}
    (h : S ≤ T) (p : T →ₗ⁅ℂ⁆ L) (q : S →ₗ⁅ℂ⁆ Q)
    (hq : ∀ x, (q x : L) = p (LieSubalgebra.inclusion h x))
    (R : A → Prop) (hp : ∀ y, p y = 0 ↔ R (y : A))
    (x : S) : q x = 0 ↔ R (x : A) := by
  have hz : q x = 0 ↔ (q x : L) = 0 :=
    ⟨fun h₀ ↦ congrArg Subtype.val h₀, fun h₀ ↦ Subtype.ext h₀⟩
  rw [hz,hq]
  exact hp (LieSubalgebra.inclusion h x)

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
variable (c : Fin n → ℝ) (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)

include hmono hodd

private theorem outerProjection_mem_fine (x : originalGradedParabolic n c) :
    (originalGradedLeviProjection n (F ∘ c)
      (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hmono hodd c) x) : g) ∈
      originalGradedParabolic n c := by
  let y := LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hmono hodd c) x
  obtain ⟨l, u, he⟩ := originalGradedParabolic_exists_split n (F ∘ c) y
  have hp : originalGradedLeviProjection n (F ∘ c) y = l :=
    originalGradedLeviLinear_split n (F ∘ c) (y : g) l u he
  have hu : (u : g) ∈ originalGradedParabolic n c := originalGradedRadical_le_parabolic n c
    (originalGradedRadical_contentTransform_le n c F hmono hodd u.property)
  have hl : (l : g) ∈ originalGradedParabolic n c := by
    have hh := (originalGradedParabolic n c).sub_mem x.property hu
    have heq : (x : g) - (u : g) = (l : g) := by
      change (x : g) = (l : g) + (u : g) at he
      rw [he]
      abel
    exact heq ▸ hh
  exact hp.symm ▸ hl

/-- The outer Levi projection restricts to the actual relative parabolic.
Its kernel is the outer nilradical, rather than a chosen complement. -/
def contentStagesOuterProjection (hm : Monotone F) (ho : ∀ x, F (-x) = -F x) : originalGradedParabolic n c →ₗ⁅ℂ⁆ contentStagesParabolicLie n c F where
  toFun x := ⟨originalGradedLeviProjection n (F ∘ c)
    (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hm ho c) x),
      outerProjection_mem_fine n c F hm ho x⟩
  map_add' x y := by
    apply Subtype.ext
    exact ((originalGradedLeviProjection n (F ∘ c)).comp
      (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hm ho c))).map_add x y
  map_smul' a x := by
    apply Subtype.ext
    exact ((originalGradedLeviProjection n (F ∘ c)).comp
      (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hm ho c))).map_smul a x
  map_lie' := by
    intro x y
    apply Subtype.ext
    exact ((originalGradedLeviProjection n (F ∘ c)).comp
      (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hm ho c))).map_lie x y

theorem contentStagesOuterProjection_apply (x : originalGradedParabolic n c) :
    (contentStagesOuterProjection n c F hmono hodd x : originalGradedLevi n (F ∘ c)) =
      originalGradedLeviProjection n (F ∘ c)
        (LieSubalgebra.inclusion (originalGradedParabolic_le_contentTransform n F hmono hodd c) x) := rfl

/-- The quotient-direction map kills exactly the outer nilradical. -/
abbrev contentStagesOuterProjection_kernel (hm : Monotone F) (ho : ∀ x, F (-x) = -F x) :=
  restricted_projection_kernel
    (originalGradedParabolic_le_contentTransform n F hm ho c)
    (originalGradedLeviProjection n (F ∘ c)) (contentStagesOuterProjection n c F hm ho)
    (contentStagesOuterProjection_apply n c F hm ho)
    (fun x ↦ x ∈ originalGradedRadical n (F ∘ c))
    (originalGradedLeviProjection_kernel n (F ∘ c))

end ClassicalFPP.SectionFour
