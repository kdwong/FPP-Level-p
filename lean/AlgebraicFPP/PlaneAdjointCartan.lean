import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAdjointExtension
import ClassicalFPP.AdaptedPositiveCartan

/-! An abelian set of self-adjoint elements extends to a Cartan
subalgebra invariant under the compact adjoint. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP.CartanPair
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "adj" => P.compactAdjoint


theorem cartan_containing (s : Set (G)) (ha : ∀ x ∈ s, adj x = x)
    (hb : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ = 0) :
    ∃ h : LieSubalgebra ℂ (G), h.IsCartanSubalgebra ∧ s ⊆ h ∧ ∀ x ∈ h, adj x ∈ h := by
  obtain ⟨t,hst,ht,hc,hm⟩ := P.exists_max_self_adjoint s ha hb
  let V := Submodule.span ℂ t
  have hV : ∀ x ∈ V, ∀ y ∈ V, ⁅x,y⁆ = 0 := by
    intro x hx y hy
    apply span_commute x t _ y hy
    intro z hz
    rw [← lie_skew,span_commute z t (hc _ hz) x hx,neg_zero]
  let h : LieSubalgebra ℂ (G) :=
    { V with lie_mem' := by intro x y hx hy; rw [hV x hx y hy]; exact V.zero_mem }
  have ab : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hV _ x.property _ y.property)⟩
  have hi : ∀ y, (∀ x ∈ t, ⁅x,y⁆ = 0) → y ∈ V := by
    intro y hy
    have hy' : ∀ x ∈ t, ⁅x,adj y⁆ = 0 := by
      intro x hx
      have he := congrArg P.compactAdjoint (hy x hx)
      rw [compactAdjoint_bracket,ht x hx,show adj 0 = 0 by simp [compactAdjoint],neg_eq_zero] at he
      exact he
    have h₁ : y + adj y ∈ V := hm _ (by rw [adj_add,compactAdjoint_involutive,add_comm])
      (fun x hx ↦ by rw [lie_add x,hy x hx,hy' x hx,add_zero])
    have he : adj (y - adj y) = -(y - adj y) := by
      have ea : adj (y - adj y) = adj y - adj (adj y) := by simp [compactAdjoint]; abel
      rw [ea,compactAdjoint_involutive,neg_sub]
    have h₂ : Complex.I • (y - adj y) ∈ V := hm _
      (by rw [compactAdjoint_smul,he,Complex.conj_I,neg_smul,smul_neg,neg_neg])
      (fun x hx ↦ by rw [lie_smul Complex.I x,lie_sub x,hy x hx,hy' x hx,sub_self,smul_zero])
    have h₃ := V.smul_mem (Complex.I)⁻¹ h₂
    rw [inv_smul_smul₀ Complex.I_ne_zero] at h₃
    have h₄ := V.smul_mem ((2:ℂ)⁻¹) (V.add_mem h₁ h₃)
    rwa [add_add_sub_cancel,←two_smul ℂ,inv_smul_smul₀ two_ne_zero] at h₄
  refine ⟨h,⟨inferInstance,le_antisymm ?_ h.le_normalizer⟩,
    fun x hx ↦ Submodule.subset_span (hst hx),P.span_closed t ht⟩
  intro y hy
  apply hi y
  intro x hx
  have hxt : x ∈ h := Submodule.subset_span hx
  have hv := (h.mem_normalizer_iff' y).mp hy x hxt
  have eq := P.compactAdjoint_ad x y ⁅x,y⁆
  rw [ht x hx,hV _ hxt _ hv,map_zero] at eq
  by_contra hn
  have hp := P.cartanHermitianForm_positive _ hn
  rw [eq,Complex.zero_re] at hp
  exact lt_irrefl _ hp

#print axioms cartan_containing
end ClassicalFPP.CartanPair
