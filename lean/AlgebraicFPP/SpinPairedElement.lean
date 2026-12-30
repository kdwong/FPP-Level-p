import AlgebraicFPP.SpinSignVector
import AlgebraicFPP.SpinCompactProduct

/-! The split Cartan in the tensor product of the two vector representations. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

/-- A diagonal tensor pairing the small row with the specified axes
of the large row. -/
def pairedElement (e : Fin c ↪ Fin n) (x : Fin c → ℂ) :
    (Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ) :=
  ∑ i, x i • (Pi.basisFun ℂ (Fin n) (e i) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i)

theorem pairedSigns_fix (e : Fin c ↪ Fin n) (x : Fin c → ℂ) (s : Signs c) :
    ((largeRow n c).tprod (smallRow n c)) (pairedSigns e s) (pairedElement e x) =
      pairedElement e x := by
  rw [pairedElement,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Representation.tprod_apply,TensorProduct.map_tmul]
  change x i • (vectorRepresentation (signLift e s) (Pi.basisFun ℂ (Fin n) (e i)) ⊗ₜ[ℂ]
    vectorRepresentation (signLift (Function.Embedding.refl _) s)
      (Pi.basisFun ℂ (Fin c) ((Function.Embedding.refl (Fin c)) i))) = _
  rw [signLift_vector,signLift_vector,TensorProduct.smul_tmul_smul,scalar_sign_square,one_smul]
  <;> rfl

theorem pairedSigns_adjoint {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (spinProduct n c) V}
    (j : IntertwiningMap ((largeRow n c).tprod (smallRow n c)) ρ)
    (e : Fin c ↪ Fin n) (x : Fin c → ℂ) (s : Signs c) :
    ρ (pairedSigns e s)⁻¹ (j (pairedElement e x)) = j (pairedElement e x) := by
  have he : ρ (pairedSigns e s) (j (pairedElement e x)) = j (pairedElement e x) := by
    rw [← j.isIntertwining,pairedSigns_fix]
  refine (congrArg (ρ (pairedSigns e s)⁻¹) he.symm).trans ?_
  rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

end ClassicalFPP.SectionSeven.Axes
