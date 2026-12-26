import ClassicalFPP.SectionSixStandardCompactRoots
import ClassicalFPP.SectionSixCoordinates

/-! Weights and coroot eigenvalues of the actual noncompact
summand of an orthogonal signature Lie algebra. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E I F K)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "J" => OrthogonalCompactIndex E I F K
local notation "opp" => orthogonalCompactOpposite E I F K
local notation "opinv" => orthogonalCompactOpposite_involutive E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "Φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signatureCompactLieHom E I F K P
local notation "coords" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "wt" => signatureChosenCompactWeight E I F K P D hθ hD

theorem signature_paired_diagonal (T : D.h) :
    (ψ T.val).val = Matrix.diagonal (signatureCartanDiagonalCoordinate (coords T)) := by
  rw [signatureChosenCompactWeight_diagonal E I F K P D hθ hD T]
  congr 1
  funext i
  rcases i with (e | i | i) | (f | k | k) <;> rfl

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]

include hθ in
theorem signature_noncompact_matrix (x : 𝔤) :
    x ∈ P.p ↔ ∀ i j, color i = color j → (Φ x).val i j = 0 := by
  have h : ∀ y : 𝔤, (Φ (complexificationLieEquiv P.theta y)).val =
      matrixTheta (color) (Φ y).val := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta E I F K
  rw [orthogonal_coordinates_noncompact (opp) (color) (Φ) h, matrixTheta_eq_neg_iff]

theorem signature_noncompact_weight (i j : J) (hij : color i ≠ color j) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧
      ∀ T : D.h, ⁅((T : P.k) : 𝔤), u⁆ =
        (signatureCartanDiagonalCoordinate (coords T) i -
          signatureCartanDiagonalCoordinate (coords T) j) • u := by
  let Y := orthogonalPairingRootVector (opp) (opinv) i j
  let u := (Φ).symm Y
  have hu : Φ u = Y := (Φ).apply_symm_apply _
  have hc := orthogonalRowColor_opposite E I F K
  have hn : i ≠ opp j := fun e ↦ hij (e.symm ▸ hc j)
  refine ⟨u,?_,?_,?_⟩
  · rw [signature_noncompact_matrix E I F K P hθ,hu]
    intro k l hkl
    change (Matrix.single i j (1 : ℂ) : Matrix J J ℂ) k l -
      (Matrix.single (opp j) (opp i) 1 : Matrix J J ℂ) k l = 0
    have h₁ : ¬ (i = k ∧ j = l) := by
      rintro ⟨rfl,rfl⟩
      exact hij hkl
    have h₂ : ¬ (opp j = k ∧ opp i = l) := by
      rintro ⟨rfl,rfl⟩
      rw [hc,hc] at hkl
      exact hij hkl.symm
    simp [h₁,h₂]
  · intro h
    exact orthogonalPairingRootVector_ne_zero (opp) (opinv) i j hn
      (hu.symm.trans (by rw [h,map_zero]))
  intro T
  have ht : Φ ((T : P.k) : 𝔤) = orthogonalPairingDiagonal (opp) (opinv)
      (signatureCartanDiagonalCoordinate (coords T)) (signatureCartanDiagonalCoordinate_opposite _) :=
    Subtype.ext (signature_paired_diagonal E I F K P D hθ hD T)
  apply (Φ).injective
  change Φ ⁅((T : P.k) : 𝔤),u⁆ = Φ ((_ - _ : ℂ) • u)
  rw [LieEquiv.map_lie,ht,hu,map_smul,hu]
  exact lie_orthogonalPairingDiagonal_rootVector _ _ _ _ _ _

theorem signature_noncompact_spectrum (T : D.h) (t : ℂ) (x : 𝔤)
    (hp : x ∈ P.p) (hx : x ≠ 0) (ht : ⁅((T : P.k) : 𝔤),x⁆ = t • x) :
    ∃ i j : J, color i ≠ color j ∧ t =
      signatureCartanDiagonalCoordinate (coords T) i -
        signatureCartanDiagonalCoordinate (coords T) j := by
  obtain ⟨i,j,hij⟩ : ∃ i j, (Φ x).val i j ≠ 0 := by
    by_contra! h
    apply hx
    apply (Φ).injective
    rw [map_zero]
    exact Subtype.ext (Matrix.ext h)
  refine ⟨i,j,fun hc ↦ hij ((signature_noncompact_matrix E I F K P hθ x).mp hp i j hc),?_⟩
  have hm := congrArg (Φ) ht
  rw [LieEquiv.map_lie,map_smul] at hm
  have he := congrArg (fun M : skewAdjointMatricesLieSubalgebra
    (orthogonalPairingMatrix (opp)) ↦ M.val i j) hm
  change ⁅(ψ T.val).val, (Φ x).val⁆ i j = t * (Φ x).val i j at he
  rw [signature_paired_diagonal E I F K P D hθ hD T, Ring.lie_def,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  apply mul_right_cancel₀ hij
  rw [← he,sub_mul]
  rw [mul_comm ((Φ x).val i j)]

end ClassicalFPP.SectionSeven
