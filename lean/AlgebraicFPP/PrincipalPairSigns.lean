import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSigns
import AlgebraicFPP.PrincipalTurnAction

/-! The conjugation signs agree in the two rows for every pair of axes. -/

noncomputable section
open Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven.Axes
namespace RealFrame

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {c d : ℕ} (f : RealFrame A B (c+d) c) (S : Matrix (A ⊕ B) (A ⊕ B) ℂ)
local notation "u" i:arg => f.axis (.inl (firstAxes c d i))
local notation "v" i:arg => f.axis (.inr i)
local notation "J" i:arg => skewUnit (f.axis (planeStart i)) (f.axis (planeEnd i))

theorem paired_scales (ho : Sᵀ * S = 1) (hb : ∀ i j, side i ≠ side j → S i j = 0)
    (hh : ∀ i, symmetricUnit (u i) (v i) * S = S * symmetricUnit (u i) (v i))
    {i j : Fin c} (h : i ≠ j) :
    ∃ z : ℂ, z*z = 1 ∧
      S * (J (leftPair (firstAxes c d) h)) = (z • (J (leftPair (firstAxes c d) h))) * S ∧
      S * (J (rightPair (c+d) h)) = (z • (J (rightPair (c+d) h))) * S := by
  have hc (k : Fin c) : side (u k) ≠ side (v k) := by
    rw [Ne,f.side_eq]
    exact (by decide : true ≠ false)
  have hk (k : Fin c) := PairedColumn.pair (hh k) (fun h ↦ hc k (congrArg side h))
    (hb _ _ (hc k)) (hb _ _ (hc k).symm)
  refine ⟨S (v i) (v i) * S (v j) (v j),?_, PairedColumn.skew (hk i).1 (hk j).1 ho,
    PairedColumn.skew (hk i).2 (hk j).2 ho⟩
  rw [mul_mul_mul_comm,PairedColumn.square (hk i).1 ho,PairedColumn.square (hk j).1 ho,one_mul]

#print axioms paired_scales
end RealFrame
end ClassicalFPP.SectionSeven.Axes
