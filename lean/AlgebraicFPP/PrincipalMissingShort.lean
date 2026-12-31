import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalLineAxes
import AlgebraicFPP.PrincipalRootSupport
import AlgebraicFPP.SignatureSplitElement

/-! Regularity in the reverse direction across a missing short root. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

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
    {c d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes c d


local notation "Q" => orthogonalSignatureMatrix (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin c ⊕ Fin c
local notation "ax" => (Sum.elim id id : Ix → Fin c)
local notation "φ" => signatureComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {P hθ f}

theorem LineAxes.diagonal (M : LineAxes P hθ f) (X : G) (j : Idx) :
    (M.F.L X) j j = 0 := by
  rw [M.matrix]
  have hs : (L) X ∈ skewAdjointMatricesLieSubalgebra (Q) := ((φ) X).property
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule] at hs
  change ((L) X)ᵀ * (Q) = (Q) * (-(L) X) at hs
  rw [orthogonalSignatureMatrix_diagonal] at hs
  have hh := Matrix.ext_iff.mpr hs j j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,Matrix.neg_apply] at hh
  cases j <;> simp [orthogonalRowColor,rowSign] at hh
  · linear_combination hh / 2
  · linear_combination -hh / 2

theorem LineAxes.missing_short (M : LineAxes P hθ f)
    (hd : d = 0) {u v : Grade c} {i j : Fin c ⊕ Fin c}
    (hw : Adjacent u v) (hs : Crosses u v i j) (hj : ax i = ax j)
    (η : Dual ℂ (Fin c → ℂ)) : M.F.ClosedCone η v u := by
  subst d
  let R : PairedLines (Fin c) (Idx) :=
    ⟨⟨fun l ↦ f.axis (.inl ((firstAxes c 0) l)),
      fun l t h ↦ (firstAxes c 0).injective (Sum.inl.inj (f.axis.injective h))⟩,
     ⟨fun l ↦ f.axis (.inr l),fun _ _ h ↦ Sum.inr.inj (f.axis.injective h)⟩,
     fun _ _ h ↦ by cases f.axis.injective h⟩
  have hf (t : Idx) : ∃ l, t = R.u l ∨ t = R.v l := by
    obtain ⟨l,rfl⟩ := f.axis.surjective t
    rcases l with l|l
    · exact ⟨l,Or.inl rfl⟩
    · exact ⟨l,Or.inr rfl⟩
  have hR (l : Fin c) : M.F.L (M.F.axis l) = R.axis l := by
    rw [M.matrix,M.axes]
    exact signatureFrame_entry P hθ f ((firstAxes c 0) l) l
  have hr : Adjacent v u := fun p q r s h₁ h₂ k ↦ by
    exact or_comm.trans ((hw q p s r ⟨h₁.2,h₁.1⟩ ⟨h₂.2,h₂.1⟩ k).trans or_comm)
  intro β hβ hv hu
  exact (M.F.no_short R hf M.diagonal hR hr (p := j) (q := i) ⟨hs.2,hs.1⟩ hj.symm hβ hv hu).elim

#print axioms LineAxes.missing_short
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
