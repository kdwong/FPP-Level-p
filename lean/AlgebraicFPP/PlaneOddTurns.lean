import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMixedMatrix
import AlgebraicFPP.SignaturePlaneTangent
import AlgebraicFPP.PlaneRotationBracket

/-! All rotations of the odd compact summand on the original signature group. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)



local notation "R" => CompactRowIndex (Fin 1) (Fin b)

def oddEntry (r b : ℕ) : CompactRowIndex (Fin 1) (Fin b) ↪
    OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b) :=
  ⟨Sum.inr,Sum.inr_injective⟩

include hθ in
theorem odd_turns [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))] :
    ∃ K : R → R → P.k, ∀ i j, (mat) (K i j).val = skewUnit ((oddEntry r b) j) ((oddEntry r b) i) := by
  have hk (i j : R) := signature_skewUnit_tangent P hθ
    (i := (oddEntry r b) j) (j := (oddEntry r b) i) rfl
  choose T hT using hk
  refine ⟨fun i j ↦ P.compactTangentEquiv.symm (T i j),fun i j ↦ ?_⟩
  rw [← P.compactTangentEquiv_inclusion,P.compactTangentEquiv.apply_symm_apply]
  exact hT i j

theorem odd_turn_matrix (i : Fin b) :
    (mat) (D.h.incl ((e) (.inr i))).val =
      Complex.I • skewUnit (oddEntry r b (.inr (.inr i))) (oddEntry r b (.inr (.inl i))) := by
  let t : Fin r ⊕ Fin b → ℝ := Sum.elim 0 (Pi.single i 1)
  have he : (d) ((e) (.inr i)) = fun j ↦ (t j : ℂ) := by
    funext j
    rw [← Basis.ofEquivFun_repr_apply,Basis.repr_self,Finsupp.single_apply]
    cases j <;> simp [t,Pi.single_apply,apply_ite Complex.ofReal,eq_comm]
  have h := signature_compact_real_coordinates_ambient (Fin 0) (Fin r) (Fin 1) (Fin b) P hθ D hD t
  rw [← he,LinearEquiv.symm_apply_apply] at h
  change (D.h.incl ((e) (.inr i))).val = _ at h
  rw [h,signatureMatrices_tmul]
  apply congrArg (Complex.I • ·)
  change (signatureRotationMatrix (Fin 0) (Fin r) (Fin 1) (Fin b) 0 (Pi.single i 1)).map (algebraMap ℝ ℂ) = _
  ext a b
  rcases a with (a|a|a)|(a|a|a) <;> rcases b with (b|b|b)|(b|b|b) <;>
    simp [oddEntry,skewUnit,single_apply, signatureRotationMatrix, compactRowRotation,
      compactPairRotation, map_apply,Matrix.diagonal_apply,Pi.single_apply] <;>
    try simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one]
  all_goals grind

end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
