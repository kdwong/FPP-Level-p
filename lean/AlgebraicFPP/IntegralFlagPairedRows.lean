import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneLifts
import AlgebraicFPP.PlaneSignatureColumns
import AlgebraicFPP.SignaturePlaneTangent

/-! The two defining actions for the two rows, with either row placed first. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {c n : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) n c)

abbrev largeMatrix (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
  (signatureRealCompactMatrix P t).submatrix (fun i : Fin n ↦ f.axis (.inl i))
    (fun i : Fin n ↦ f.axis (.inl i))

abbrev smallMatrix (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
  (signatureRealCompactMatrix P t).submatrix (fun i : Fin c ↦ f.axis (.inr i))
    (fun i : Fin c ↦ f.axis (.inr i))

include hθ in
theorem both_rows {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hp : HasSignatureAction P) (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (v : Basis (Fin n) ℂ V) (w : Basis (Fin c) ℂ W) :
    ∃ (a₁ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (a₂ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W),
      MatrixOn a₁ v (largeMatrix P f) ∧ MatrixOn a₂ w (smallMatrix P f) := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨d,hd⟩ := signature_columns P hp
  have e (i : Idx) : orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) i = side i := by
    cases i <;> rfl
  have eq (t) (i j : Fin n ⊕ Fin c)
      (hm : signatureRealCompactMatrix P t (f.axis i) (f.axis j) ≠ 0) : side i = side j := by
    apply (f.side_eq i j).mp
    rw [← e,← e]
    exact of_not_not fun h ↦ hm ((signatureRealCompactMatrix_properties P hθ t).2 _ _ h)
  have hl : ∀ t i (j : Fin n), signatureRealCompactMatrix P t i (f.axis (.inl j)) ≠ 0 →
      i ∈ Set.range (fun l : Fin n ↦ f.axis (.inl l)) := by
    intro t i j h
    obtain ⟨i,rfl⟩ := f.axis.surjective i
    rcases i with i|i
    · exact ⟨i,rfl⟩
    cases eq _ _ _ h
  have hs : ∀ t i (j : Fin c), signatureRealCompactMatrix P t i (f.axis (.inr j)) ≠ 0 →
      i ∈ Set.range (fun l : Fin c ↦ f.axis (.inr l)) := by
    intro t i j h
    obtain ⟨i,rfl⟩ := f.axis.surjective i
    rcases i with i|i
    · cases eq _ _ _ h
    exact ⟨i,rfl⟩
  obtain ⟨l,h₁⟩ := defining_row R.separates hc d (signatureRealCompactMatrix P) hd
    (fun i : Fin n ↦ f.axis (.inl i)) (f.axis.injective.comp Sum.inl_injective) hl v
  obtain ⟨r,h₂⟩ := defining_row R.separates hc d (signatureRealCompactMatrix P) hd
    (fun i : Fin c ↦ f.axis (.inr i)) (f.axis.injective.comp Sum.inr_injective) hs w
  exact ⟨l,r,h₁,h₂⟩

#print axioms both_rows
end RowRotation
end ClassicalFPP.OrdinaryGrading
