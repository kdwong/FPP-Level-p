import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureRowDifferential
import AlgebraicFPP.RationalRowMatrices
import AlgebraicFPP.SpinRowChange
import AlgebraicFPP.SignaturePlaneTangent

/-! The smaller defining representation can be taken with its whole
plane action in the given real frame. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
open SectionSeven.Axes
variable {n c : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
local notation "U₀" => orthogonalCompactBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "V₀" => orthogonalCompactBasisInverse (Fin ε) (Fin a) (Fin δ) (Fin b)
variable (f : RealFrame (CompactRowIndex (Fin ε) (Fin a))
    (CompactRowIndex (Fin δ) (Fin b)) n c)
local notation "D₀" => signaturePlane P hθ f

open private signature_preserves_colors from AlgebraicFPP.SignatureRowDifferential

theorem signature_row_change (t : AlgebraicGroupLieAlgebra ℂ (A)) :
    signatureRealCompactMatrix P t * (U₀) = (U₀) * ((φ) (P.inclusion t)).val := by
  change ((signatureComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)) (P.inclusion t)).val * _ = _
  rw [signaturePairedComplexificationEquiv_val,signatureComplexificationEquiv_val,
    ← mul_assoc, ← mul_assoc,orthogonalCompactBasis_mul_inverse,one_mul]

theorem signature_small_type (hp : HasSignatureAction P) (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    {I : Type} [Fintype I] [DecidableEq I] {z : Bool}
    (u : I → Idx) (hu : FullRow (color) z u)
    (hv : FullRow (color) z (fun i ↦ f.axis (.inr i))) :
    ∃ r : RationalRepresentation A₀ (I → ℂ), DualPlaneType (D₀) r (smallRow n c) ∧
      ∀ (Y : D.h) (x : I → ℂ) i, P.compactRationalAction r Y x i =
        (dC) (fun j ↦ (basis₀) j Y) (u i) * x i := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨V,_,_,d,b₀,hd⟩ := hp
  obtain ⟨r,hr⟩ := rational_row_matrices hs hc d b₀ (fun t ↦ ((φ) (P.inclusion t)).val)
    hd u hu.inj (fun t i j h ↦ hu.cover i
      ((signature_preserves_colors P hθ t i (u j) h).trans (hu.same j)))
  have hdif (t : AlgebraicGroupLieAlgebra ℂ (A)) (x : I → ℂ) :
      infinitesimal r t x = ((φ) (P.inclusion t)).val.submatrix u u *ᵥ x := hr t x
  refine ⟨r,?_,?_⟩
  · have hU : PreservesRows (color) (U₀) := by
      rintro (i | i) (j | j) h <;> first | exact (h rfl).elim | rfl
    have hV : PreservesRows (color) (V₀) := by
      rintro (i | i) (j | j) h <;> first | exact (h rfl).elim | rfl
    have h₁ : (V₀) * (U₀) = 1 := orthogonalCompactBasis_inverse_mul _ _ _ _
    have h₂ : (U₀) * (V₀) = 1 := orthogonalCompactBasis_mul_inverse _ _ _ _
    let v := fun i : Fin c ↦ f.axis (.inr i)
    let M := fun p ↦ (signatureRealCompactMatrix P ((D₀) p)).submatrix v v
    refine dual_small_of_skew (D₀) r (rowChange hu hv hU hV h₁ h₂) M ?_ ?_ ?_
    · intro p
      change (signatureRealCompactMatrix P ((D₀) p)).transpose.submatrix v v = _
      rw [(signatureRealCompactMatrix_properties P hθ _).1]
      rfl
    · intro p x
      dsimp only [M]
      rw [signaturePlane_matrix]
      exact f.small_action p x
    intro p x
    rw [hdif]
    exact rowChange_action hu hv hU hV h₁ h₂
      (signatureRealCompactMatrix_properties P hθ _).2 (signature_row_change P _) x
  · intro Y x i
    change infinitesimal r (P.compactTangentEquiv Y.val) x i = _
    rw [hdif,P.compactTangentEquiv_inclusion,signature_compact_diagonal P hθ D hD Y]
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,hu.inj.eq_iff]

end ClassicalFPP.SectionSix
