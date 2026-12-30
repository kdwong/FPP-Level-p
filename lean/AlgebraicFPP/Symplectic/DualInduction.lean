import AlgebraicFPP.Symplectic.DualInducingCharacter
import AlgebraicFPP.Symplectic.DualInflation
import AlgebraicFPP.Symplectic.InnerActionTwist
import AlgebraicFPP.Symplectic.ConjugateGK
import AlgebraicFPP.Symplectic.SemilinearCohomology

/-! Conjugation commutes with the two actual inductions on the block datum. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open RationalComodule
namespace BlockInductionCoordinates
open Representations

theorem dual_principal {Z : Representations.{0} Q.leviPair} (h : Q.IsPrincipalSeries Z) :
    Q.dualCoordinates.IsPrincipalSeries (Q.leviAnti.obj Z) := by
  obtain ⟨U,Y,e,hu,hy,he⟩ := h
  let L := Q.leviAnti.iso Z
  let N := Q.splitLeviAnti.iso Y
  refine ⟨Q.borelAnti.obj U,Q.splitLeviAnti.obj Y,Antilinear.hom L.e N.e e,
    Q.dual_inducing hu,?_,?_⟩
  · exact Q.splitLeviAnti.transport.coinduced N (Q.borelAnti.iso U)
      (j := LieSubalgebra.inclusion Q.borel_le)
      (j' := LieSubalgebra.inclusion Q.dualCoordinates.borel_le) (fun _ ↦ rfl) hy
  exact Q.leviAnti.transport.zuckerman L N
    (r := Q.cartanRestriction.toCoalgHom.toLinearMap)
    (r' := Q.dualCoordinates.cartanRestriction.toCoalgHom.toLinearMap)
    Q.realCartan_apply he

theorem dual_restriction_apply (b : ℂ ⊗[ℝ] A) :
    Q.realLevi.equiv (Q.restriction b) =
      Q.dualRestriction ((F.conjugation.coordinate.equiv.trans
        (innerCoordinateEquiv R.separates (C.flagPoint⁻¹)).toAlgEquiv.toLinearEquiv) b) := by
  rw [Q.realLevi_apply,C.flag_inv]
  change _ = Q.restriction (C.flagCoordinates
    (C.flagCoordinates (F.conjugation.coordinate.equiv b)))
  rw [C.flagCoordinates_involutive]

variable (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))

theorem dual_induced {Z : Representations.{0} Q.leviPair} {Y : Representations.{0} P}
    (h : Q.IsCohomologicallyInduced Z Y) :
    Q.dualCoordinates.IsCohomologicallyInduced (Q.leviAnti.obj Z)
      (Y.conjugateModule F.conjugation sep) := by
  obtain ⟨U,N,hu,hn,hy⟩ := h
  refine ⟨Q.parabolicAnti.obj U,Q.conjugateAmbient.obj N,Q.dual_inflation hu,?_,?_⟩
  · exact Q.conjugateAmbient.transport.coinduced (Q.conjugateAmbient.iso N) (Q.parabolicAnti.iso U)
      (j := Q.parabolic.incl) (j' := Q.dualCoordinates.parabolic.incl) (fun _ ↦ rfl) hn
  rw [d.dual_degree]
  let T := (conjugateTransport F.conjugation sep).translate C.flagPoint
  exact T.derived Q.conjugateAmbient.transport (T.iso Y) (Q.conjugateAmbient.iso N)
    (r := Q.restriction.toCoalgHom.toLinearMap)
    (r' := Q.dualCoordinates.restriction.toCoalgHom.toLinearMap) Q.dual_restriction_apply hy

/-- No irreducibility or invariant form is needed for this step. -/
theorem dual_selects {X : Representations.{0} P} (h : Q.Selects X) :
    Q.dualCoordinates.Selects (X.conjugateModule F.conjugation sep) := by
  obtain ⟨Z,Y,N,i,j,hz,hy,hi,hj,hin,hon⟩ := h
  let T := conjugateTransport F.conjugation sep
  let L := T.iso N
  let S := T.iso Y
  let J' := T.iso X
  exact ⟨Q.leviAnti.obj Z,T.obj Y,T.obj N,Antilinear.hom L.e S.e i,
    Antilinear.hom L.e J'.e j,Q.dual_principal hz,Q.dual_induced sep hy,
    (L.intertwines_iff S _).mpr hi,(L.intertwines_iff J' _).mpr hj,
    (Antilinear.injective_iff L.e S.e _).mpr hin,Antilinear.surjective L.e J'.e hon⟩

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
