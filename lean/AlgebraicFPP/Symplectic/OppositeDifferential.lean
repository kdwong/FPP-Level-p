import AlgebraicFPP.Symplectic.SplitBorelReal
import AlgebraicFPP.Symplectic.DualSlots
import ClassicalFPP.SectionSixBorelCompactWeights

/-! The normalized inducing differential for the opposite flag. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open RationalComodule
namespace BlockInductionCoordinates
open ClassicalFPP.SectionSix

private theorem paired_scalar (a b c : ℝ) (z : ℂ) :
    ((-a + b + c : ℝ) : ℂ) * (-conj z) = conj (((a + -b + -c : ℝ) : ℂ) * z) := by
  rw [map_mul,Complex.conj_ofReal]
  push_cast
  ring

/-- The split exponents are unchanged by dualization. The inner
reflection changes their signs and the signs of the half-sum shifts. -/
theorem reflected_differential (x : g) :
    (∑ i, ((d.dual.leviContent (d.dualSlots.symm (Q.order i)).1 +
        d.dual.splitExponent (d.dualSlots.symm (Q.order i)) +
        d.dual.splitRho (d.dualSlots.symm (Q.order i)) : ℝ) : ℂ) *
      Q.splitLie (F.conjugation.lie x) i i) =
    conj (∑ i, ((d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
      d.splitRho (Q.order i) : ℝ) : ℂ) * Q.splitLie x i i) := by
  let f (i : Fin (p+q)) := conj (((d.leviContent (Q.order i).1 +
    d.splitExponent (Q.order i) + d.splitRho (Q.order i) : ℝ) : ℂ) * Q.splitLie x i i)
  rw [map_sum]
  change _ = ∑ i, f i
  rw [← Equiv.sum_comp (d.mirrorPerm Q.order) f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = f (unitarySplitReflection Q.order i)
  have hb : (Q.order (unitarySplitReflection Q.order i)).1 = (Q.order i).1 :=
    by simp only [unitarySplitReflection,Equiv.apply_symm_apply]
  unfold f
  rw [d.dualSlot_content,d.dualSlot_exponent,d.dualSlot_rho,Q.splitLie_diagonal,
    hb,unitarySplitExponent_reflection,unitarySplitRho_reflection]
  exact paired_scalar _ _ _ _

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
