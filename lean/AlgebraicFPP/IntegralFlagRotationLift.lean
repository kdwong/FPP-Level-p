import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRowPair
import ClassicalFPP.SectionSixSignedRotations

/-! Lifting real rotations from the individual coordinate planes. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RowRotation

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "M" => Matrix I I ℝ



variable {V K : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (u : I → V) (P : K → Prop)

/-- An elementary rotation acts as the identity on every other axis. -/
def ContainsPlanes : Prop :=
  ∀ i j : I, i ≠ j → ∀ a b : ℝ, a^2 + b^2 = 1 →
    ∃ k, P k ∧
      ρ k (u i) = (a : ℂ) • u i - (b : ℂ) • u j ∧
      ρ k (u j) = (b : ℂ) • u i + (a : ℂ) • u j ∧
      ∀ t, t ≠ i → t ≠ j → ρ k (u t) = u t

theorem ContainsPlanes.rotations
    (h : ContainsPlanes ρ u P) (h₀ : P 1)
    (hm : ∀ g k, P g → P k → P (g*k)) (hi : ∀ g, P g → P g⁻¹) :
    SectionSix.HasRotations ρ u P := by
  intro X hx hd
  let col (Y : M) (t : I) := ∑ i, (Y i t : ℂ) • u i
  let B (Y : M) := Yᵀ * Y = 1 ∧ Y.det = 1 ∧
    ∃ g, P g ∧ ∀ t, col Y t = ρ g (col X t)
  have hr : Invariant B := by
    rintro Y ⟨ho,hd',g,hg,hY⟩ i j hij a b hab
    obtain ⟨Z,hZ,h₁,h₂⟩ := pair_rotation Y hij a b hab
    obtain ⟨k,hk,ha,hb,ht⟩ := h i j hij a b hab
    refine ⟨Z,⟨h₁.trans ho,h₂.trans hd',k*g,hm _ _ hk hg,?_⟩,hZ⟩
    intro t
    rw [map_mul,Module.End.mul_apply,← hY]
    unfold col
    rw [map_sum]
    apply pair_sum hij
    · rw [hZ.1,hZ.2.1,map_smul,map_smul,ha,hb]
      push_cast
      module
    intro l hli hlj
    rw [map_smul,ht l hli hlj,hZ.2.2 l hli hlj]
  obtain ⟨_,_,g,hg,he⟩ := generation (B := B) (fun _ h ↦ h.1) (fun _ h ↦ h.2.1) hr
    ⟨X,hx,hd,1,h₀,fun _ ↦ by rw [map_one,Module.End.one_apply]⟩
  refine ⟨g⁻¹,hi _ hg,fun t ↦ ?_⟩
  have hc : col 1 t = u t := by simp [col,Matrix.one_apply]
  rw [← hc,he,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

#print axioms ContainsPlanes.rotations
end RowRotation
end ClassicalFPP.OrdinaryGrading
