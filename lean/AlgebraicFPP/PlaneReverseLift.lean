import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpecialPoint
import AlgebraicFPP.PlaneSignedLift
import AlgebraicFPP.PlanePositiveQuotient

/-! Even simultaneous orientation reversals belong to the compact plane stabilizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A


open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable [ρ : P.pairCoordinates.Presentation]
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)



local notation "ι" => Fin r × Bool
local notation "e₀" => Function.Embedding.refl (Fin r)
local notation "U₁" => (S.onList (e₀)).pair

def reverseMatrix (a : Fin r → ℤˣ) : Matrix (ι) (ι) ℂ :=
  diagonal (fun t ↦ if t.2 then ((a t.1).val : ℂ) else 1)

theorem reverse_orthogonal (a : Fin r → ℤˣ) :
    (reverseMatrix a)ᵀ * reverseMatrix a = 1 := by
  rw [reverseMatrix,diagonal_transpose,diagonal_mul_diagonal,←diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  rcases Int.units_eq_one_or (a i.1) with h|h <;> cases he : i.2 <;> simp [h,he]

theorem reverse_det (a : Fin r → ℤˣ) (ha : (∏ i, a i) = 1) :
    (reverseMatrix a).det = 1 := by
  rw [reverseMatrix,det_diagonal,Fintype.prod_prod_type]
  have ht : (∏ i, (a i).val) = (1:ℤ) := by
    simpa only [map_prod,Units.coeHom_apply,map_one] using congrArg (Units.coeHom ℤ) ha
  simp [← Int.cast_prod,ht]

theorem reverse_commute (x : Fin r → ℝ) (a : Fin r → ℤˣ) :
    ⁅planeDiagonal x,reverseMatrix a⁆ = 0 := by
  rw [planeDiagonal,reverseMatrix,LieRing.of_associative_ring_bracket,
    diagonal_mul_diagonal,diagonal_mul_diagonal,sub_eq_zero]
  congr 1
  exact funext fun i ↦ mul_comm _ _

local notation "v₀" x:arg => rationalStabilizerRestriction P.adjoint (F.H x)
local notation "B₀" x:arg => rationalStabilizerCoordinate P.adjoint (F.H x)
include W hd hc in
theorem lift_reversal (hl : (U₁).Simultaneous c)
    (x : Fin r → ℝ) (a : Fin r → ℤˣ) (ha : (∏ i, a i) = 1) :
    ∃ p : WithConv ((B₀ x) →ₐ[ℂ] ℂ), (U₁).SpecialPoint c (pointPullback (v₀ x) p) ∧
      array c (pointPullback (v₀ x) p) = (U₁).along (reverseMatrix a) := by
  cases hl with
  | @of_group B _ _ _ _ H hB u hu d hs _ _ he =>
    obtain ⟨k,hk⟩ := (hs.image (reverseMatrix a)).mpr ⟨reverse_orthogonal a, reverse_det a ha⟩
    have hp := he k
    rw [hk] at hp
    have ho := (W.preserves_rows c hd ρ.separates hc (pointPullback u k)).2
    obtain ⟨p,hp'⟩ := (fixes_iff ρ hc c F.L hd F.faithful (F.H x) _ ho).mpr (by
      rw [hp,W.grade,← S.gl_grade (e₀) x (fun i hi ↦ (hi ⟨i,rfl⟩).elim),
        (U₁).along_comm (reverse_orthogonal a)]
      exact reverse_commute _ _)
    exact ⟨p,.of_lift H hB u hu d hs he k hp'.symm,(congrArg (array c) hp').trans hp⟩

#print axioms lift_reversal
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
