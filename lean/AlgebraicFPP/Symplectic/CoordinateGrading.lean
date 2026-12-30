import AlgebraicFPP.Symplectic.CoordinateStabilizer
import AlgebraicFPP.Symplectic.CoordinateParabolic
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.OppositeParabolicRoots

/-! Graded parabolics with identified Cartans and grading elements. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

namespace ParabolicCoordinates
variable {a : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)}
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (u : Identifies P.pairCoordinates S.pairCoordinates a j)

theorem zero_space (R : ProperThetaStableParabolic P I) :
    R.l.toSubmodule = (zeroRealRootSubalgebra R.C.h R.grading).toSubmodule := by
  rw [R.levi_space,zeroRealRootSubalgebra_root_space] <;> rfl

theorem graded_subalgebras (R : ProperThetaStableParabolic P I)
    (U : ProperThetaStableParabolic S J)
    (hm : U.C.h.map j.toLieHom = R.C.h) (hg : j U.grading.val = R.grading.val) :
    U.q.map j.toLieHom = R.q ∧ U.l.map j.toLieHom = R.l ∧ U.u.map j.toLieHom = R.u := by
  have ht : (j.ofSubalgebras U.C.h R.C.h hm) U.grading = R.grading := Subtype.ext hg
  refine ⟨?_,?_,?_⟩
  · apply LieSubalgebra.toSubmodule_injective
    change U.q.toSubmodule.map j.toLinearEquiv.toLinearMap = R.q.toSubmodule
    rw [U.parabolic_eq_nonnegative_submodule,R.parabolic_eq_nonnegative_submodule,
      nonnegativeRootSubalgebra_map_of_complex_lieEquiv j _ _ hm,ht]
  · apply LieSubalgebra.toSubmodule_injective
    change U.l.toSubmodule.map j.toLinearEquiv.toLinearMap = R.l.toSubmodule
    rw [zero_space U,zero_space R,zeroRealRootSubalgebra_map_of_complex_lieEquiv j _ _ hm,ht]
  · apply LieSubalgebra.toSubmodule_injective
    change U.u.toSubmodule.map j.toLinearEquiv.toLinearMap = R.u.toSubmodule
    have he := gradedRootSum_map_of_complex_lieEquiv j U.C.h R.C.h hm U.grading
      (fun r ↦ 0 < r)
    rw [ht] at he
    simp only [ProperThetaStableParabolic.u,positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    exact he

/-- The original coordinate map determines the maps on the Levi,
the parabolic and the nilradical. -/
def of_grading (R : ProperThetaStableParabolic P I)
    (U : ProperThetaStableParabolic S J)
    (hI : AlgebraicPointsSeparate I) (hJ : AlgebraicPointsSeparate J)
    (hm : U.C.h.map j.toLieHom = R.C.h) (hg : j U.grading.val = R.grading.val) :
    ParabolicCoordinates R U where
  group := a
  subgroup := (restriction_equiv u R U hI hJ hg).choose
  lie := j
  levi := j.ofSubalgebras _ _ (graded_subalgebras R U hm hg).2.1
  parabolic := j.ofSubalgebras _ _ (graded_subalgebras R U hm hg).1
  radical := (j.ofSubalgebras _ _ (graded_subalgebras R U hm hg).2.2).toLinearEquiv
  full := u
  square := (restriction_equiv u R U hI hJ hg).choose_spec
  levi_eq _ := rfl
  parabolic_eq _ := rfl
  radical_eq _ := rfl

end ParabolicCoordinates
end ClassicalFPP
