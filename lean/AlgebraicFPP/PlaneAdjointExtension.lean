import SharedGK.Modules.Basic
import AlgebraicFPP.CartanAdjointRoots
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
  (P : CartanPair A g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "adj" => P.compactAdjoint

theorem adj_add (x y : G) : adj (x+y) = adj x + adj y := by
  simp [compactAdjoint,add_comm]

theorem span_closed (s : Set (G)) (ha : ∀ x ∈ s, adj x = x)
    (x) (hx : x ∈ Submodule.span ℂ s) : adj x ∈ Submodule.span ℂ s := by
  induction hx using Submodule.span_induction with
  | mem y h => rw [ha y h]; exact Submodule.subset_span h
  | zero => simp [compactAdjoint]
  | add y z _ _ hy hz => rw [adj_add]; exact Submodule.add_mem _ hy hz
  | smul t y _ hy => rw [compactAdjoint_smul]; exact Submodule.smul_mem _ _ hy

theorem span_commute (x : G) (s : Set (G)) (h : ∀ y ∈ s, ⁅x,y⁆ = 0)
    (y) (hy : y ∈ Submodule.span ℂ s) : ⁅x,y⁆ = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => exact lie_zero x
  | add y z _ _ hy hz => rw [lie_add x y z,hy,hz,add_zero]
  | smul t y _ hy => rw [lie_smul t x y,hy,smul_zero]

theorem exists_max_self_adjoint (s : Set (G))
    (ha : ∀ x ∈ s, adj x = x) (hb : ∀ x ∈ s, ∀ y ∈ s, ⁅x,y⁆ = 0) :
    ∃ t : Set (G), s ⊆ t ∧ (∀ x ∈ t, adj x = x) ∧
      (∀ x ∈ t, ∀ y ∈ t, ⁅x,y⁆ = 0) ∧
      ∀ y, adj y = y → (∀ x ∈ t, ⁅x,y⁆ = 0) → y ∈ Submodule.span ℂ t := by
  let T : Set (Set (G)) := {u | s ⊆ u ∧ (∀ x ∈ u, adj x = x) ∧
    (∀ x ∈ u, ∀ y ∈ u, ⁅x,y⁆ = 0)}
  let f := fun u : Set (G) ↦ finrank ℂ (Submodule.span ℂ u)
  have nb : T.Nonempty := ⟨s,Set.Subset.rfl,ha,hb⟩
  have hfin : (f '' T).Finite := (Set.finite_Iic (finrank ℂ (G))).subset (by
    rintro _ ⟨u,_,rfl⟩
    exact (Submodule.span ℂ u).finrank_le)
  obtain ⟨_,⟨t,⟨hs,ht,hc⟩,rfl⟩,hm⟩ := Set.exists_max_image (f '' T) id hfin (nb.image f)
  refine ⟨t,hs,ht,hc,?_⟩
  intro y hy hz
  have h : insert y t ∈ T := by
    refine ⟨hs.trans (Set.subset_insert _ _),?_,?_⟩
    · rintro x (rfl|hx)
      · exact hy
      exact ht _ hx
    rintro a (rfl|ha') b (rfl|hb')
    · exact lie_self _
    · rw [← lie_skew,hz _ hb',neg_zero]
    · exact hz _ ha'
    exact hc _ ha' _ hb'
  have e := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (Set.subset_insert y t)) (show f (insert y t) ≤ f t from hm _ ⟨_,h,rfl⟩)
  rw [e]
  exact Submodule.subset_span (Set.mem_insert _ _)
#print axioms exists_max_self_adjoint
end ClassicalFPP.CartanPair
