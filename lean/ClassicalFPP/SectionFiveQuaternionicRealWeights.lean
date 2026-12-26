import ClassicalFPP.BasisReality
import ClassicalFPP.SectionFiveQuaternionicCoordinateWeights
import ClassicalFPP.ParabolicCoordinateConjugation

/-! Reality of the original quaternionic compact coordinate weights. -/

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

private theorem imaginary_tmul_conjugation {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Y : L) : complexificationConjugation L (Complex.I ⊗ₜ[ℝ] Y) =
      -(Complex.I ⊗ₜ[ℝ] Y) := by
  rw [complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul]

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "b" => originalQuaternionicCompactCartanBasis p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

attribute [local irreducible] originalQuaternionicCompactCartanBasis
  originalQuaternionicCoordinateWeight

/-- Imaginary compact-real elements have real coordinates in the original Cartan basis. -/
theorem originalQuaternionicCompactCartanBasis_repr_imaginary_real
    (Z : T) (Y : (P).kReal)
    (hZ : (((Z : T).val : (P).k) : G) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (i : Fin p ⊕ Fin q) : ((b).repr Z i).im = 0 := by
  let j : T →ₗ[ℂ] G := ((P).k.incl.toLinearMap).comp (T).incl.toLinearMap
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hb (k : Fin p ⊕ Fin q) :
      (realLieConjugation g₀) (j (b k)) = -j (b k) := by
    have hex : ∃ Y : (P).kReal, j (b k) = Complex.I ⊗ₜ[ℝ] (Y : g₀) :=
      originalQuaternionicCompactCartanBasis_imaginary_compact p q k
    obtain ⟨Y, hY⟩ := hex
    exact (congrArg (complexificationConjugation g₀) hY).trans
      ((imaginary_tmul_conjugation (Y : g₀)).trans (congrArg Neg.neg hY.symm))
  have hz : (realLieConjugation g₀) (j Z) = -j Z := by
    exact (congrArg (complexificationConjugation g₀) hZ).trans
      ((imaginary_tmul_conjugation (Y : g₀)).trans (congrArg Neg.neg hZ.symm))
  exact basis_repr_im_eq_zero_of_conjugation (b) j hj
    (realLieConjugation g₀).toLinearMap hb Z hz i

/-- Weights with real coordinate values are real on imaginary compact-real elements. -/
theorem originalQuaternionicCoordinateWeight_real (a : Fin p ⊕ Fin q → ℝ)
    (Z : T) (Y : (P).kReal)
    (hZ : (((Z : T).val : (P).k) : G) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
    (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ)) Z).im = 0 := by
  rw [originalQuaternionicCompactWeight_eval_coordinates,
    originalQuaternionicCoordinateWeight_coordinates, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi := originalQuaternionicCompactCartanBasis_repr_imaginary_real p q Z Y hZ i
  simp [Complex.mul_im, hi]

end ClassicalFPP.SectionFive
