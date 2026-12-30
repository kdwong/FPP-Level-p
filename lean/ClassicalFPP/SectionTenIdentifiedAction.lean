import ClassicalFPP.SectionTenCoinducedTransport

/-! An identification which is the identity on the compact algebra
preserves the action at every point. -/
noncomputable section
namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule

variable {A g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]
  {j : h ≃ₗ⁅ℂ⁆ g}

theorem point_fixed (u : Identifies P Q (BialgEquiv.refl ℂ A) j)
    (hA : AlgebraicPointsSeparate A) (X : Representations.{0} P)
    (p : A →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (u.pull hA X).coaction v = atPoint p X.coaction v :=
  congrArg (LinearMap.tensorComponent p.toLinearMap) (LinearMap.congr_fun (u.coact_fixed hA X) v)

end ClassicalFPP.SectionTen.Identifies
