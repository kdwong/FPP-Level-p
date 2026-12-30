import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import AlgebraicFPP.Symplectic.ChamberCompactPoints
import AlgebraicFPP.Symplectic.ChamberCompactPermutations

/-! The relative compact representative of a pair of chambers related by a transposition. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}

theorem hExchangeRelativeReordering (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s) :
    let σ := Equiv.swap (e 0) (e 1)
    let P := endQuaternionSymplecticHom s (endQuaternionPermutation σ)
    (chamberCompactReordering m) a * ((chamberCompactReordering m) (quaternionicExchangeChamber s e a))⁻¹ =
      (complexMatrixPoint s m) (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (P, 1)), P) := by
  intro σ P
  let Q (p : Equiv.Perm (Fin s)) := endQuaternionSymplecticHom s (endQuaternionPermutation p)
  let R (p : Equiv.Perm (Fin s)) := (complexMatrixPoint s m)
    (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q p, 1)), Q p)
  have hQ (p q : Equiv.Perm (Fin s)) : Q (p.trans q) = Q q * Q p := by
    apply Subtype.ext
    have h (z : Fin s ⊕ Fin s → ℂ) (j : Fin s ⊕ Fin s) :
        (Q (p.trans q)).val.mulVec z j = (Q q).val.mulVec ((Q p).val.mulVec z) j := by
      change (endQuaternionMatrix s (endQuaternionPermutation (p.trans q))).mulVec z j =
        (endQuaternionMatrix s (endQuaternionPermutation q)).mulVec
          ((endQuaternionMatrix s (endQuaternionPermutation p)).mulVec z) j
      rw [hNativePermutationMatrix, hNativePermutationMatrix, hNativePermutationMatrix]
      cases j <;> rfl
    ext j k
    have hv := h (Pi.single k (1 : ℂ)) j
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
    exact hv
  have hR (p q : Equiv.Perm (Fin s)) : R (p.trans q) = R q * R p := by
    dsimp only [R]
    rw [← (complexMatrixPoint s m).map_mul, hQ]
    change (complexMatrixPoint s m)
        (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q q * Q p, 1)), Q q * Q p) =
      (complexMatrixPoint s m)
        (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q q, 1)) *
          symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (Q p, 1)), Q q * Q p)
    have hpair : (Q q * Q p, (1 : Matrix.symplecticGroup (Fin m) ℂ)) =
        (Q q, 1) * (Q p, 1) := by simp
    rw [hpair, map_mul, map_mul]
  have hChamber (c : QuaternionicOrdinaryChamber s) : (chamberCompactReordering m) c = R c.1 := by
    change WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s
      (endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) c)) (Q c.1)) = _
    rw [hChamberPositiveAssembly]
    exact (hComplexMatrixPoint _ _).symm
  rw [hChamber, hChamber]
  change R a.1 * (R (a.1.trans σ))⁻¹ = R σ
  have hcancel : R σ * R (a.1.trans σ) = R a.1 := by
    rw [← hR]
    congr 1
    apply Equiv.ext; intro j
    exact Equiv.swap_apply_self _ _ _
  calc
    _ = (R σ * R (a.1.trans σ)) * (R (a.1.trans σ))⁻¹ :=
      congrArg (fun q ↦ q * (R (a.1.trans σ))⁻¹) hcancel.symm
    _ = R σ := by rw [mul_assoc, mul_inv_cancel, mul_one]

end ClassicalFPP.SectionFive.Chamber
