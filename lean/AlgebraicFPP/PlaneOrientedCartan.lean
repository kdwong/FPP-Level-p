import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignOrder
import AlgebraicFPP.OrdinarySplitGrading
import ClassicalFPP.AdaptedPositiveCartan

/-! The positive system of the split parabolic, refined by its compact rotations. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven SectionSeven.PlaneRotation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "adj" => P.compactAdjoint


variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]

theorem oriented_cartan (S : G) (hr : complexificationConjugation g S = S)
    (hp : complexificationLieEquiv P.theta S = -S) (k : ι → (G))
    (hk : ∀ i, adj (k i) = k i) (hc : ∀ i, ⁅S,k i⁆ = 0)
    (hd : ∀ i j, ⁅k i,k j⁆ = 0)
    (p : LieSubalgebra ℂ (G)) (he : p = nonnegativeAdjointSubalgebra S)
    (d : p →ₗ⁅ℂ⁆ End ℂ V) (hz : ∀ X : p, X.val = S → d X = 0)
    (hw : ∀ i, ∀ X : G, X ≠ 0 → ⁅S,X⁆ = 0 → ∀ w : ℂ,
      ⁅k i,X⁆ = w • X → w = 0 ∨ w = 4 ∨ w = -4) :
    ∃ C : PositiveCartan (G), P.StableCartan C ∧ S ∈ C.h ∧ C.h ≤ p ∧
      positiveRootSubalgebra C.h C.positiveElement ≤ p ∧
      ∃ u : ι → C.h, (∀ i, (u i).val = k i) ∧ Oriented C p d u := by
  have ha : adj S = S := by rw [CartanPair.compactAdjoint,hr,hp,neg_neg]
  obtain ⟨h,hH,hb,ht⟩ := P.cartan_containing (insert S (Set.range k))
    (by rintro _ (rfl|⟨i,rfl⟩); exact ha; exact hk i)
    (by
      rintro _ (rfl|⟨i,rfl⟩) _ (rfl|⟨j,rfl⟩)
      · exact lie_self _
      · exact hc j
      · rw [←lie_skew,hc,neg_zero]
      exact hd i j)
  let H : h := ⟨S,hb (Set.mem_insert _ _)⟩
  let u : ι → h := fun i ↦ ⟨k i,hb (.inr ⟨i,rfl⟩)⟩
  obtain ⟨Y,hY,hy⟩ := chamber_two_steps h H (∑ i, u i)
  let C : PositiveCartan (G) := {h := h, positiveElement := Y, regular := hY}
  have hsub : C.h ≤ p := he.symm ▸ C.cartan_le_nonnegativeAdjoint H
  refine ⟨C,(fun x ↦ ht x.val x.property),H.property,hsub,?_,u,fun _ ↦ rfl,
    oriented_of_order C hsub d H u (hz _ rfl) (fun a ha' ↦ (hy a ha').2) hw⟩
  rw [he]
  apply C.positive_le_nonnegativeAdjoint H _ fun a h₁ ↦ (hy a h₁).1
  intro a
  obtain ⟨v,hv,hne⟩ := a.val.exists_ne_zero
  exact eigenvalues_real P S hr hp _ v hne (IsKilling.lie_eq_smul_of_mem_rootSpace hv H)

#print axioms oriented_cartan
end ClassicalFPP.OrdinaryGrading
