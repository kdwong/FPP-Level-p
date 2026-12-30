import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCompactWeightData
import AlgebraicFPP.UnitarySignatureFixed
import AlgebraicFPP.LinearTraceProjection
import ClassicalFPP.CartanEigenspaces

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix SectionSix
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The signature matrix is self-adjoint. -/
theorem signature_adjoint (p q : ℕ) :
    (unitarySignatureMatrix p q).conjTranspose = unitarySignatureMatrix p q := by
  rw [signature_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    cases he : UnitarySection.row p q i <;> simp [rowSign,he]
  · simp [conjTranspose_apply,diagonal_apply,h,Ne.symm h]

variable [NeZero (p+q)] {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) [P.pairCoordinates.Presentation]
  (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q)))

/-- For the special unitary real form one may take the diagonal
Cartan and order the compact roots by distinct real diagonal entries.
The central correction subtracts the same scalar from all entries. -/
theorem specialCompact_weights
    (ht : ∀ x, M.φ (complexificationLieEquiv P.theta x) = (J) * M.φ x * (J))
    (hr : ∀ x, M.φ (complexificationConjugation g x) = -((J) * (M.φ x)ᴴ * (J)))
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) :
    ∃ D : CompactWeightData P, D.HasKillingNorm := by
  have hreal (X : P.k) : M.φ (complexificationConjugation g X.val) = -(M.φ X.val)ᴴ := by
    have h := congrArg Matrix.conjTranspose (ht X.val).symm
    rw [conjTranspose_mul,conjTranspose_mul,signature_adjoint,
      (cartan_compact_iff_complexTheta_fixed P _).mp X.property,← Matrix.mul_assoc] at h
    rw [hr,h]
  let Z := Matrix.diagonal fun i : Fin (p+q) ↦ (i.val : ℂ)
  let x := M.traceProjection Z
  have hz (i j) (h : i ≠ j) : M.φ x i j = 0 := by
    simp [x,M.phi_traceProjection,Z,diagonal_apply,one_apply,h]
  have hx : x ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    apply M.injective
    rw [ht,← signature_fixed]
    exact fun i j he ↦ hz i j (ne_of_apply_ne _ he)
  let U : M.compactDiagonal P := ⟨⟨x,hx⟩,hz⟩
  have hU : Function.Injective fun i ↦ (M.φ U.val.val i i).re := by
    intro i j he
    change (M.φ x i i).re = (M.φ x j j).re at he
    simp only [x,M.phi_traceProjection,Matrix.sub_apply,Z,diagonal_apply_eq,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,Complex.sub_re,Complex.natCast_re,
      sub_left_inj] at he
    exact Fin.ext (by exact_mod_cast he)
  obtain ⟨D,_,_,hD⟩ := M.compact_data P hreal hp hk U hU
  exact ⟨D,hD⟩

end ClassicalFPP.CompactFactor
