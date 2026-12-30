import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.AlgebraicCohomology

/-! The restriction of the two actions under a change of coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

open Representations

variable {l m : Type} [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P₀ : GKCoordinates A l} [P₀.Presentation] {Q₀ : GKCoordinates B m} [Q₀.Presentation]
  {j₀ : m ≃ₗ⁅ℂ⁆ l} (u₀ : Identifies P₀ Q₀ a j₀) (hA : AlgebraicPointsSeparate A)
  (f : l →ₗ⁅ℂ⁆ g) (k : m →ₗ⁅ℂ⁆ h)
  (he : ∀ x, j (k x) = f (j₀ x))


include he in
theorem pull_counit {X : Representations.{0} P} {Z : Representations.{0} P₀}
    (d : X.V →ₗ[ℂ] Z.V) (hd : IntertwinesRestriction f LinearMap.id X Z d) :
    IntertwinesRestriction k LinearMap.id (u.pull hB X) (u₀.pull hB Z) d := by
  constructor
  · intro x v
    change d (X.action (j (k x)) v) = Z.action (j₀ x) (d v)
    rw [he,hd.1]
  apply Eq.symm
  apply colinear_of_algebraicPoints (c := (u.pull hB X).coaction)
    (d := (u₀.pull hB Z).coaction) hB d
  intro p v
  rw [u.point,u₀.point]
  exact (atPoint_natural (p.comp a.toBialgHom.toAlgHom) (c := X.coaction) (d := Z.coaction)
    d hd.2.symm v).symm

include he in
/-- A map out of the restricted module can be written in either set of
coordinates, with the same underlying linear map. -/
theorem reverse_restriction (Y : Representations.{0} Q) (Z : Representations.{0} P₀)
    (d : Y.V →ₗ[ℂ] Z.V) :
    IntertwinesRestriction k LinearMap.id Y (u₀.pull hB Z) d ↔
      IntertwinesRestriction f LinearMap.id (u.reverse.pull hA Y) Z d := by
  constructor
  · intro hd
    constructor
    · intro x v
      obtain ⟨z,rfl⟩ := j₀.surjective x
      change d (Y.action (j.symm (f (j₀ z))) v) = Z.action (j₀ z) (d v)
      rw [← he, LieEquiv.symm_apply_apply]
      exact hd.1 z v
    apply Eq.symm
    apply colinear_of_algebraicPoints (c := (u.reverse.pull hA Y).coaction) (d := Z.coaction) hA d
    intro p v
    have hp := atPoint_natural (p.comp a.symm.toBialgHom.toAlgHom)
      (c := Y.coaction) (d := (u₀.pull hB Z).coaction) d hd.2.symm v
    have heq : (p.comp a.symm.toBialgHom.toAlgHom).comp a.toBialgHom.toAlgHom = p :=
      AlgHom.ext fun y ↦ congrArg p (a.symm_apply_apply y)
    rw [u₀.point,heq] at hp
    rw [u.reverse.point]
    exact hp.symm
  · intro hd
    constructor
    · intro x v
      have hv := hd.1 (j₀ x) v
      change d (Y.action (j.symm (f (j₀ x))) v) = Z.action (j₀ x) (d v) at hv
      rw [← he,LieEquiv.symm_apply_apply] at hv
      exact hv
    apply Eq.symm
    apply colinear_of_algebraicPoints (c := Y.coaction) (d := (u₀.pull hB Z).coaction) hB d
    intro p v
    have hp := atPoint_natural (p.comp a.toBialgHom.toAlgHom)
      (c := (u.reverse.pull hA Y).coaction) (d := Z.coaction) d hd.2.symm v
    have heq : (p.comp a.toBialgHom.toAlgHom).comp a.symm.toBialgHom.toAlgHom = p :=
      AlgHom.ext fun y ↦ congrArg p (a.apply_symm_apply y)
    rw [u.reverse.point,heq] at hp
    rw [u₀.point]
    exact hp.symm

end Identifies
end ClassicalFPP.SectionTen
