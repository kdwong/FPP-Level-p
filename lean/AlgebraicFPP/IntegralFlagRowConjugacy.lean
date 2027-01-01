import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagIndependent
import AlgebraicFPP.IntegralFlagInvariantForms
import AlgebraicFPP.IntegralFlagNumberedBases
import AlgebraicFPP.IntegralFlagRowActions
import AlgebraicFPP.IntegralFlagRowPoint
import AlgebraicFPP.IntegralFlagConjugacy

/-! The compact actions on the numbered rows of a retained integral block. -/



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
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)



open TauCeti.Comodule PlaneRotation CompactFactor
variable {P f} (d : Actions P f)

include hθ in
theorem Actions.conjugacy (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (x : Fin (R.c+R.d) → ℂ) (y : Fin R.c → ℂ)
    (hx : ∀ i, atPoint k d.large (R.extendedBasis i) = x i • R.extendedBasis i)
    (hy : ∀ i, atPoint k d.small (R.initialBasis i) = y i • R.initialBasis i)
    (X : G) (i j : Fin (R.c+R.d) ⊕ Fin R.c) :
    L (atPoint k P.adjoint X) (f.axis i) (f.axis j) * Sum.elim x y j =
      Sum.elim x y i * L X (f.axis i) (f.axis j) := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨c,hd⟩ := signature_columns P hp
  have e (i : Idx) : orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) i = side i := by
    cases i <;> rfl
  have eq (t) (i j : Fin (R.c+R.d) ⊕ Fin R.c)
      (hm : signatureRealCompactMatrix P t (f.axis i) (f.axis j) ≠ 0) : side i = side j := by
    apply (f.side_eq i j).mp
    rw [← e,← e]
    exact of_not_not fun h ↦ hm ((signatureRealCompactMatrix_properties P hθ t).2 _ _ h)
  have hl : ∀ t i (j : Fin (R.c+R.d)), signatureRealCompactMatrix P t i (f.axis (.inl j)) ≠ 0 →
      i ∈ Set.range (fun l : Fin (R.c+R.d) ↦ f.axis (.inl l)) := by
    intro t i j h
    obtain ⟨i,rfl⟩ := f.axis.surjective i
    rcases i with i|i
    · exact ⟨i,rfl⟩
    cases eq _ _ _ h
  have hs : ∀ t i (j : Fin R.c), signatureRealCompactMatrix P t i (f.axis (.inr j)) ≠ 0 →
      i ∈ Set.range (fun l : Fin R.c ↦ f.axis (.inr l)) := by
    intro t i j h
    obtain ⟨i,rfl⟩ := f.axis.surjective i
    rcases i with i|i
    · cases eq _ _ _ h
    exact ⟨i,rfl⟩
  let B := Pi.basisFun ℂ (Idx)
  let z := (Sum.elim x y) ∘ f.axis.symm
  have hdiag : LinearMap.toMatrix B B (atPoint k c) = diagonal z := by
    have hv (i : Idx) : atPoint k c (B i) = z i • B i := by
      obtain ⟨i,rfl⟩ := f.axis.surjective i
      simp only [z,Function.comp_apply,Equiv.symm_apply_apply]
      cases i with
      | inl i =>
        exact row_point ρP.separates hc c _ hd _
          (f.axis.injective.comp Sum.inl_injective) hl R.extendedBasis d.top k i _ (hx i)
      | inr i =>
        exact row_point ρP.separates hc c _ hd _
          (f.axis.injective.comp Sum.inr_injective) hs R.initialBasis d.bot k i _ (hy i)
    ext i j
    rw [LinearMap.toMatrix_apply,hv,map_smul,Basis.repr_self,Finsupp.smul_apply]
    by_cases h : i = j <;> simp [Finsupp.single_apply,diagonal_apply,h,eq_comm]
  have hh := compact_matrix_conjugacy ρP hc c B (L) (by
    intro t
    rw [show B = Pi.basisFun ℂ (Idx) from rfl, LinearMap.toMatrix_eq_toMatrix']
    exact hd t) k X
  rw [hdiag] at hh
  simpa only [mul_diagonal,Matrix.diagonal_mul,z,Function.comp_apply,Equiv.symm_apply_apply] using
    congrArg (fun m : Matrix (Idx) (Idx) ℂ ↦ m (f.axis i) (f.axis j)) hh

#print axioms Actions.conjugacy
end RowRotation
end ClassicalFPP.OrdinaryGrading
