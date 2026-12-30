import ClassicalFPP.PairedMatrixEnvelope

/-! The center of the paired orthogonal algebra and of any of its real forms. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "R" => orthogonalPairingRootVector o ho
local notation "E" i:arg j:arg => (Matrix.single i j (1 : ℂ) : Matrix J J ℂ)

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

include ho in
/-- A paired orthogonal algebra in dimension greater than two is centerless. -/
theorem orthogonal_center (hc : 2 < Fintype.card J)
    (X : L) (hx : ∀ Y : L, ⁅X,Y⁆ = 0) : X = 0 := by
  let T := Subalgebra.centralizer ℂ ({X.val} : Set (Matrix J J ℂ))
  have ht (i j : J) : (R i j).val ∈ T := by
    change ∀ Y ∈ ({X.val} : Set (Matrix J J ℂ)), Y * (R i j).val = (R i j).val * Y
    intro Y hY
    obtain rfl := Set.mem_singleton_iff.mp hY
    have he : ⁅X.val,(R i j).val⁆ = 0 := congrArg Subtype.val (hx (R i j))
    rwa [Ring.lie_def,sub_eq_zero] at he
  have hs : Supported ∅ X.val := by
    apply supported_of_commutes o (fun _ ↦ Iff.rfl)
    · intro i j
      exact neg_eq_iff_eq_neg.mp
        ((mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property i j).symm
    intro i j _ _
    have hs' : ∀ Y ∈ ({X.val} : Set (Matrix J J ℂ)), Y * (E i j) = E i j * Y :=
      single_mem_of_paired o ho hc T ht i j
    exact hs' X.val (Set.mem_singleton _)
  apply Subtype.ext
  ext i j
  change X.val i j = 0
  exact not_ne_iff.mp (fun h ↦ (hs i j h).1)

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]

include ho in
/-- Centerlessness descends to any real form. -/
theorem orthogonal_real_center (hc : 2 < Fintype.card J)
    (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ L) (x : g) (hx : ∀ y : g, ⁅x,y⁆ = 0) : x = 0 := by
  have hz (w : ℂ ⊗[ℝ] g) : ⁅(1:ℂ) ⊗ₜ[ℝ] x,w⁆ = 0 := by
    change LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) ((1:ℂ) ⊗ₜ[ℝ] x) w = 0
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | tmul a y =>
      change ⁅(1:ℂ) ⊗ₜ[ℝ] x,a ⊗ₜ[ℝ] y⁆ = 0
      rw [LieAlgebra.ExtendScalars.bracket_tmul,hx,TensorProduct.tmul_zero]
    | add y z hy hz => rw [map_add,hy,hz,add_zero]
  have h : (1:ℂ) ⊗ₜ[ℝ] x = 0 := by
    apply e.injective
    change e _ = e 0
    rw [map_zero]
    apply orthogonal_center o ho hc
    intro Y
    rw [← e.apply_symm_apply Y,← e.map_lie,hz,map_zero]
  have hr := congrArg (fun z ↦ TensorProduct.lid ℝ g (Complex.reLm.rTensor g z)) h
  simpa using hr

end ClassicalFPP.CompactFactor
