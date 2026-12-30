import AlgebraicFPP.GradedOrthogonalBlock
import ClassicalFPP.PairedCentralizerCut

/-! The two supported ideals of the grading centralizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (s : Set J) (H : g)
  (ho : Function.Involutive o)
  (hs : ∀ i, o i ∈ s ↔ i ∈ s) (d : J → ℂ)
  (hd : (φ H).val = Matrix.diagonal d)
  (he : ∀ i j, d i = d j → (i ∈ s ↔ j ∈ s))

theorem block_disjoint {X : g} (hx : X ∈ block φ s H) (hy : X ∈ block φ sᶜ H) : X = 0 := by
  apply φ.injective
  change φ X = φ 0
  rw [map_zero]
  apply Subtype.ext
  ext i j
  change (φ X).val i j = 0
  by_contra hn
  exact (hy.1 i j hn).1 ((hx.1 i j hn).1)

theorem block_unique {X Y X' Y' : g}
    (hx : X ∈ block φ s H) (hy : Y ∈ block φ sᶜ H)
    (hx' : X' ∈ block φ s H) (hy' : Y' ∈ block φ sᶜ H)
    (heq : X + Y = X' + Y') : X = X' ∧ Y = Y' := by
  have h : X - X' = Y' - Y := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact heq.trans (add_comm _ _)
  have h0 := block_disjoint φ s H ((block φ s H).sub_mem hx hx')
    (h.symm ▸ (block φ sᶜ H).sub_mem hy' hy : X - X' ∈ block φ sᶜ H)
  exact ⟨sub_eq_zero.mp h0,(sub_eq_zero.mp (h.symm.trans h0)).symm⟩

include hd in
theorem centralizer_coordinates (X : g) :
    ⁅X,H⁆ = 0 ↔ ⁅(φ X).val,Matrix.diagonal d⁆ = 0 := by
  rw [← hd]
  have heq : (φ ⁅X,H⁆).val = ⁅(φ X).val,(φ H).val⁆ := congrArg Subtype.val (φ.map_lie X H)
  rw [← heq]
  constructor
  · intro h
    rw [h,map_zero] <;> rfl
  intro h
  exact φ.injective (show φ ⁅X,H⁆ = φ 0 by rw [map_zero]; exact Subtype.ext h)

include ho hs hd he in
/-- The centralizer is the direct sum of the two supported algebras
whenever no eigenvalue occurs on both sides of the decomposition. -/
theorem block_decomposition (X : g) (hx : ⁅X,H⁆ = 0) :
    ∃ Y ∈ block φ s H, ∃ Z ∈ block φ sᶜ H, Y + Z = X := by
  have hm := (centralizer_coordinates φ H d hd X).mp hx
  have part (t : Set J) (ht : ∀ i, o i ∈ t ↔ i ∈ t) :
      ∃ Y ∈ block φ t H, (φ Y).val = cut t (φ X).val := by
    let M := (⟨_,cut_skew ho ht (φ X)⟩ :
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    refine ⟨φ.symm M,⟨?_,?_⟩,?_⟩
    · rw [φ.apply_symm_apply]
      exact cut_supported _ _
    · rw [centralizer_coordinates φ H d hd,φ.apply_symm_apply]
      exact cut_commute t hm
    rw [φ.apply_symm_apply]
    <;> rfl
  obtain ⟨Y,hY,eY⟩ := part s hs
  obtain ⟨Z,hZ,eZ⟩ := part sᶜ (fun i ↦ not_congr (hs i))
  refine ⟨Y,hY,Z,hZ,φ.injective ?_⟩
  change φ (Y + Z) = φ X
  rw [map_add]
  apply Subtype.ext
  change (φ Y).val + (φ Z).val = (φ X).val
  rw [eY,eZ,cut_add_compl he hm]

end ClassicalFPP.CompactFactor
