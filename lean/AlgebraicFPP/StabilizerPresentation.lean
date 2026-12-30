import AlgebraicFPP.ParabolicData
import ClassicalFPP.SectionTenParabolicUnique
import ClassicalFPP.SectionTenGradingParabolic

/-! Independence of the Lie data from the presentation of the compact Levi. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
set_option autoImplicit false

variable {A g I J : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing I] [HopfAlgebra ℂ I]
  [CommRing J] [HopfAlgebra ℂ J] [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P I)
  (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] J) (hs : Function.Surjective r)
  (hr : RingHom.ker r.toAlgHom.toRingHom =
    rationalStabilizerIdeal P.adjoint.coact (Q.grading : ℂ ⊗[ℝ] g))

private theorem parabolic_eq : Q.q = nonnegativeRootSubalgebra Q.C.h Q.grading :=
  LieSubalgebra.toSubmodule_injective <|
    Q.parabolic_space.trans (nonnegativeRootSubalgebra_root_space Q.C.h Q.grading).symm

private theorem levi_eq : Q.l = zeroRealRootSubalgebra Q.C.h Q.grading :=
  LieSubalgebra.toSubmodule_injective <|
    Q.levi_space.trans (zeroRealRootSubalgebra_root_space Q.C.h Q.grading).symm

/-- Present the stabilizer of the same grading by a second Hopf quotient. -/
def presentStabilizer : ProperThetaStableParabolic P J :=
  ofStabilizer P Q.C Q.grading Q.imaginary_compact Q.grading_real Q.adapted
    (by rw [← parabolic_eq Q]; exact Q.proper)
    (by rw [← parabolic_eq Q]; exact Q.theta_stable) r hs hr

theorem parabolicData_presentStabilizer :
    parabolicData Q = parabolicData (presentStabilizer Q r hs hr) :=
  ParabolicData.unique _ _ rfl rfl (parabolic_eq Q) (levi_eq Q) rfl
    Q.u Q.projection_kernel (presentStabilizer Q r hs hr).projection_kernel

end ClassicalFPP.ABPTV
