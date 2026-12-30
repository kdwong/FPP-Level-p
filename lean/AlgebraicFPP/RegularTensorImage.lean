import SharedGK.Modules.Basic
import AlgebraicFPP.RegularRectangle
import AlgebraicFPP.SpinTensorTranspose
import AlgebraicFPP.SpinLineSymmetry

/-! Regularity of the element whose paired entries have distinct
nonzero squares. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

open Module SectionSeven.Axes

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
  {c d : ℕ} (u : Fin (c+d) ≃ L) (v : Fin c ≃ R) (y : Fin c → ℂ)

local notation "ι₀" => firstAxes c d

private theorem regular_rectangle_of_coordinates (M : Matrix L R ℂ)
    (hM : ∀ a j, M (u a) (v j) = if a = (ι₀) j then y j else 0)
    (hd : d ≤ 1) (hy : ∀ i, y i ≠ 0) (hs : Function.Injective fun i ↦ y i * y i) :
    RegularRectangle M := by
  let f : R ↪ L := (v.symm.toEmbedding.trans (ι₀)).trans u.toEmbedding
  refine RegularRectangle.of_distinct M f (fun x ↦ y (v.symm x)) ?_ (fun _ ↦ hy _)
    (hs.comp v.symm.injective) ?_
  · intro a i
    obtain ⟨b,rfl⟩ := u.surjective a
    obtain ⟨j,rfl⟩ := v.surjective i
    change M (u b) (v j) = if u b = u ((ι₀) (v.symm (v j))) then y (v.symm (v j)) else 0
    simp only [v.symm_apply_apply,u.apply_eq_iff_eq,hM]
  · have bound (a : L) (ha : a ∉ Set.range f) : c ≤ (u.symm a).val := by
      by_contra! he
      let i : Fin c := ⟨(u.symm a).val,he⟩
      apply ha
      refine ⟨v i,?_⟩
      change u ((ι₀) (v.symm (v i))) = a
      rw [v.symm_apply_apply,show (ι₀) i = u.symm a by rfl,u.apply_symm_apply]
    intro a b ha hb
    have ha' := bound a ha
    have hb' := bound b hb
    apply u.symm.injective
    exact Fin.ext (by omega)

theorem regular_tensor_image
    (T : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) →ₗ[ℂ] Matrix L R ℂ)
    (hT : ∀ a i, T (pairedBasis (c+d) c (a,i)) = Matrix.single (u a) (v i) 1)
    (hd : d ≤ 1) (hy : ∀ i, y i ≠ 0) (hs : Function.Injective fun i ↦ y i * y i) :
    RegularRectangle (T (pairedElement (ι₀) y)) := by
  refine regular_rectangle_of_coordinates u v y _ ?_ hd hy hs
  intro a j
  have he : pairedElement (ι₀) y =
      ∑ i, y i • pairedBasis (c+d) c ((ι₀) i,i) := by
    simp only [pairedElement,pairedBasis,Basis.tensorProduct_apply]
  rw [he,map_sum,Matrix.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul,hT,Matrix.smul_apply]
    simp [Matrix.single,eq_comm]
  · intro i _ hij
    rw [map_smul,hT,Matrix.smul_apply]
    simp [Matrix.single,hij]
  · simp

end ClassicalFPP.SectionSix
