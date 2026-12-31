import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTangentCircles
import AlgebraicFPP.PlaneRotationEigen
import AlgebraicFPP.PlaneOrientedCartan
import ClassicalFPP.CartanEigenspaces

/-! The split grading and the orientation of the double rotations. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

open SectionSeven.SignedOrder PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}

namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q)


variable (a : Grade r) (Y : Fin r → P.k)
    (hreal : ∀ X i j, F.L (complexificationConjugation g X) i j = conj (F.L X i j))
    (hy : ∀ i, F.L (Y i).val = Complex.I • R.circle i)
    {V : Type} [AddCommGroup V] [Module ℂ V]

include W hreal hy in
theorem oriented (p : LieSubalgebra ℂ (G)) (he : p = nonnegativeAdjointSubalgebra (F.H a.val))
    (d : p →ₗ⁅ℂ⁆ End ℂ V) (hz : ∀ X : p, X.val = F.H a.val → d X = 0) :
    ∃ D : PositiveCartan (G), P.StableCartan D ∧ F.H a.val ∈ D.h ∧ D.h ≤ p ∧
      positiveRootSubalgebra D.h D.positiveElement ≤ p ∧
      ∃ k : Fin r → D.h, (∀ i, (k i).val = (2:ℂ) • (Y i).val) ∧ Oriented D p d k := by
  refine oriented_cartan P (F.H a.val) (F.real _) (F.split _) (fun i ↦ (2:ℂ) • (Y i).val) ?_ ?_ ?_ p he d hz ?_
  · intro i
    have hc : complexificationConjugation g (Y i).val = -(Y i).val := by
      apply F.faithful
      ext r₁ r₂
      rw [hreal,map_neg,hy]
      have aux (i j : J) : conj ((Matrix.single i j (1:ℂ)) r₁ r₂) =
          Matrix.single i j (1:ℂ) r₁ r₂ := by
        rw [Matrix.single_apply]; split <;> simp
      simp only [circle,skewUnit,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul,map_mul,
        map_add,map_sub,aux,Complex.conj_I,neg_mul]
    rw [CartanPair.compactAdjoint_smul,map_ofNat,CartanPair.compactAdjoint,hc,map_neg,neg_neg,
      (cartan_compact_iff_complexTheta_fixed P _).mp (Y i).property]
  · intro i
    apply F.faithful
    rw [LieHom.map_lie,W.grade,map_zero,map_smul,hy,lie_smul,lie_smul,all_commute,smul_zero,smul_zero]
  · intro i j
    by_cases e : i = j
    · subst j; exact lie_self _
    have dis {i k : Fin r} (h : i ≠ k) : R.circle i * R.circle k = 0 := by
      rw [←R.circle_support k,←Matrix.mul_assoc,←Matrix.mul_assoc,
        (R.circle_disjoint h.symm).2,Matrix.zero_mul,Matrix.zero_mul]
    apply F.faithful
    rw [LieHom.map_lie,map_zero,map_smul,map_smul,hy,hy,smul_lie,lie_smul,Ring.lie_def,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      dis e,dis (Ne.symm e),sub_self,smul_zero,smul_zero]
  intro i X hn hc w hw
  refine R.grade_eigen i a (X := F.L X) (θ := Complex.I) ?_ ?_ Complex.I_mul_I ?_
  · exact fun e ↦ hn (F.faithful (e.trans (map_zero F.L).symm))
  · rw [←W.grade,←LieHom.map_lie,hc,map_zero]
  rw [←hy,←map_smul,←LieHom.map_lie,hw,map_smul]

#print axioms oriented
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
