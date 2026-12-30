import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair
import AlgebraicFPP.ReflectionTangent
import AlgebraicFPP.ReflectionRegular
import AlgebraicFPP.ReflectionFinite

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]

namespace ReflectionPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (C : ReflectionPair H Q)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

theorem rational (h : H.group.IsRational ρ) : Q.group.IsRational (C.compact ρ) :=
  ⟨C.cosets.induced_locally_finite ρ h.1,
    C.cosets.regular_induced ρ C.coord C.onto C.point C.regular h⟩

theorem primary_tangent (h : IsGKModule H ρ σ) (Y : Q.group.Lie)
    (v : V × V) (f : Module.Dual ℂ V) :
    ∃ b, (∀ a, Q.group.point a b = f (C.cosets.value ρ a v)) ∧
      Q.group.tangent Y b = f (σ (C.p (Q.embedding Y)) v.1) := by
  obtain ⟨X,rfl⟩ := C.cosets.tangent_surj C.coord C.onto C.point C.regular Y
  obtain ⟨b,hb⟩ := C.cosets.regular_value ρ C.coord C.onto C.point C.regular h.1 v f
  obtain ⟨c,hc,he⟩ := h.2.2 X v.1 f
  have hp : C.coord b = c := by
    apply H.group.separates
    intro k
    simp only [C.point,hb,C.cosets.value_pos,hc]
  refine ⟨b,hb,?_⟩
  rw [C.tangent,← he,← hp]
  exact LinearMap.congr_fun (coordinateTangentMap_functional C.coord X) b

theorem secondary_tangent (h : IsGKModule H ρ σ) (Y : Q.group.Lie)
    (v : V × V) (f : Module.Dual ℂ V) :
    ∃ b, (∀ a, Q.group.point a b = f (C.cosets.value ρ (C.cosets.r * a) v)) ∧
      Q.group.tangent Y b =
        f (σ (C.p (Q.adjoint C.cosets.r (Q.embedding Y))) v.2) := by
  obtain ⟨Z,hZ,hA⟩ := Q.equivariant C.cosets.r Y
  obtain ⟨b,hb,he⟩ := C.primary_tangent ρ σ h Z (C.cosets.translate ρ C.cosets.r v) f
  obtain ⟨c,hc,hd⟩ := hZ b
  refine ⟨c,fun a ↦ ?_,?_⟩
  · rw [hc,hb,C.cosets.value_translate,mul_assoc (C.cosets.r * a),inv_mul_cancel,mul_one]
  · rw [hd,he,hA]
    change f (σ _ (C.cosets.value ρ C.cosets.r v)) = _
    rw [C.cosets.value_reflection]

/-- Verification of the two compatibility conditions for the
representation induced from the determinant-one subgroup. -/
theorem isGK (h : IsGKModule H ρ σ) : IsGKModule Q (C.compact ρ) (C.differential σ) := by
  refine ⟨C.rational ρ h.1,C.compatible ρ σ h,?_⟩
  intro Y v f
  obtain ⟨b,hb,he⟩ := C.primary_tangent ρ σ h Y v (f.comp (LinearMap.inl ℂ V V))
  obtain ⟨c,hc,hf⟩ := C.secondary_tangent ρ σ h Y v (f.comp (LinearMap.inr ℂ V V))
  refine ⟨b+c,fun a ↦ ?_,?_⟩
  · rw [map_add,hb,hc,LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
    unfold compact
    rw [C.cosets.induced_apply]
    simp
  · rw [map_add,he,hf,LinearMap.comp_apply,LinearMap.comp_apply,← map_add,C.differential_apply]
    simp

end ReflectionPair
end ABPTV
end ClassicalFPP
