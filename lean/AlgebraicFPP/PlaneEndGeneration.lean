import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndLieAction

/-! Generation of the rectangular block by the grade and rotations. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing


variable {J I : Type} [Fintype J] [DecidableEq J] {u v : J}
    (f : I ↪ J) (hu : ∀ i, u ≠ f i) (hv : ∀ i, v ≠ f i)


variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {D : Finset I}
    {H E : g} {K : I → I → g} {i j : I} {M N : I → g}
    (ρ : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hr : Function.Injective ρ)


include hu hv hr in
theorem generated (huv : u ≠ v) (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hcard : 2 < D.card) (hH : ρ H = symmetricUnit u (f i) + symmetricUnit v (f j))
    (hE : ρ E = skewUnit v u)
    (hK : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ρ (K a b) = skewUnit (f b) (f a)) :
    ∃ M N, Placement D H E K i j M N := by
  obtain ⟨t,ht,ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j}:Finset I).card < D.card by simpa [hne] using hcard)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht'
  let X := ⁅K i t,H⁆
  have hX : ρ X = symmetricUnit u (f t) := by
    rw [show X = ⁅K i t,H⁆ from rfl,LieHom.map_lie,hK _ hi _ ht (Ne.symm ht'.1),hH,lie_add,
      row_bracket f hu,row_bracket f hv]
    simp [rotated,hne,hne.symm,(Ne.symm ht'.1),(Ne.symm ht'.2)]
  let M : I → g := fun a ↦ if a = t then X else ⁅K t a,X⁆
  have hM (a) (ha : a ∈ D) : ρ (M a) = symmetricUnit u (f a) := by
    unfold M
    split
    · subst a; exact hX
    rename_i han
    rw [LieHom.map_lie,hK t ht a ha (Ne.symm han),hX,row_bracket f hu]
    simp [rotated,(Ne.symm han)]
  refine ⟨M,(fun a ↦ ⁅E,M a⁆),of_matrices f hu hv ρ hr huv hi hj hne hH hE hK hM ?_⟩
  intro a ha
  rw [LieHom.map_lie,hE,hM a ha,col_bracket f hu hv huv]

#print axioms generated
end ClassicalFPP.SectionSeven.PlaneEnd
