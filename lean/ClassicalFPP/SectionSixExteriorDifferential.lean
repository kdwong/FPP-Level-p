import ClassicalFPP.SectionSixMultilinearDifferential
import ClassicalFPP.SectionSixEquivariantExterior
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! Differentiation of exterior powers and tensor products. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

open Function Representation
variable {n : ℕ} {ρ : Representation ℂ K V}
  {σ : Representation ℂ K W} {D : Module.End ℂ V}

/-- A column is preserved infinitesimally, with the indicated diagonal
entries. No order on the remaining terms is required. -/
def ColumnDiagonal {ι : Type} (D : Module.End ℂ V) (v : ι → V) (a : ι → ℂ) : Prop :=
  ∀ i, D (v i) - a i • v i ∈ Submodule.span ℂ (v '' {j | j ≠ i})

namespace HasRegularDifferential

theorem exterior (v : Fin n → V)
    (h : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x)) :
    HasRegularDifferential κ Y (fun k ↦ columnAction ρ n k (exteriorPower.ιMulti ℂ n v))
      (∑ i, exteriorPower.ιMulti ℂ n (update v i (D (v i)))) := by
  have he : (fun k ↦ columnAction ρ n k (exteriorPower.ιMulti ℂ n v)) =
      (fun k ↦ exteriorPower.ιMulti ℂ n (ρ k ∘ v)) :=
    funext fun k ↦ exteriorPower.map_apply_ιMulti (ρ k) v
  rw [he]
  have hd := multilinear (exteriorPower.ιMulti ℂ n).toMultilinearMap
    (fun k ↦ ρ k ∘ v) (D ∘ v) (fun i ↦ h (v i))
  rw [map_one] at hd
  exact hd

theorem exterior_diagonal {v : Fin n → V} {a : Fin n → ℂ}
    (h : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x))
    (hv : ColumnDiagonal D v a) :
    HasRegularDifferential κ Y (fun k ↦ columnAction ρ n k (exteriorPower.ιMulti ℂ n v))
      ((∑ i, a i) • exteriorPower.ιMulti ℂ n v) := by
  suffices he : (∑ i, exteriorPower.ιMulti ℂ n (update v i (D (v i)))) =
      (∑ i, a i) • exteriorPower.ιMulti ℂ n v by rw [← he]; exact exterior v h
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L := (exteriorPower.ιMulti ℂ n).toMultilinearMap.toLinearMap v i
  have hz : Submodule.span ℂ (v '' {j | j ≠ i}) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j ≠ i at hj
    change exteriorPower.ιMulti ℂ n (update v i (v j)) = 0
    exact (exteriorPower.ιMulti ℂ n).map_eq_zero_of_eq _ (i := j) (j := i)
      (by rw [update_of_ne hj, update_self]) hj
  have hd : L (D (v i) - a i • v i) = 0 := hz (hv i)
  rw [map_sub, map_smul, sub_eq_zero] at hd
  have hi : L (v i) = exteriorPower.ιMulti ℂ n v := by
    change exteriorPower.ιMulti ℂ n (update v i (v i)) = _
    rw [update_eq_self]
  rw [hi] at hd
  exact hd

theorem tensor_weight {a b : ℂ} {v : V} {w : W}
    (h : HasRegularDifferential κ Y (fun k ↦ ρ k v) (a • v))
    (h' : HasRegularDifferential κ Y (fun k ↦ σ k w) (b • w)) :
    HasRegularDifferential κ Y (fun k ↦ ρ.tprod σ k (v ⊗ₜ[ℂ] w))
      ((a + b) • (v ⊗ₜ[ℂ] w)) := by
  have hd := h.tensor h'
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, map_one, Module.End.one_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul] at hd ⊢
  exact hd

section Many
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]

theorem many (G : K → ∀ i, Module.End ℂ (U i)) (v d : ∀ i, U i)
    (h : ∀ i, HasRegularDifferential κ Y (fun k ↦ G k i (v i)) (d i))
    (hG : ∀ i, G 1 i (v i) = v i) :
    HasRegularDifferential κ Y (fun k ↦ PiTensorProduct.map (G k) (PiTensorProduct.tprod ℂ v))
      (∑ i, PiTensorProduct.tprod ℂ (update v i (d i))) := by
  simp only [PiTensorProduct.map_tprod]
  have hd := multilinear (PiTensorProduct.tprod ℂ) (fun k i ↦ G k i (v i)) d h
  rw [funext hG] at hd
  exact hd

theorem many_weight (G : K → ∀ i, Module.End ℂ (U i)) (v : ∀ i, U i) (a : ι → ℂ)
    (h : ∀ i, HasRegularDifferential κ Y (fun k ↦ G k i (v i)) (a i • v i))
    (hG : ∀ i, G 1 i (v i) = v i) :
    HasRegularDifferential κ Y (fun k ↦ PiTensorProduct.map (G k) (PiTensorProduct.tprod ℂ v))
      ((∑ i, a i) • PiTensorProduct.tprod ℂ v) := by
  have hd := many G v (fun i ↦ a i • v i) h hG
  simp only [MultilinearMap.map_update_smul, update_eq_self, Finset.sum_smul] at hd ⊢
  exact hd

end Many

end HasRegularDifferential
end ClassicalFPP.SectionSix
