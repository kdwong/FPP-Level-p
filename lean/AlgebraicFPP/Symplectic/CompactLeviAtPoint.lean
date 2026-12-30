import ClassicalFPP.SectionTenPairSubalgebras
import ClassicalFPP.SectionFourNormalizedStagesInput

/-! The inclusion of the compact Levi and its action at algebraic points. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing


open RationalComodule SectionTen

section Restriction
variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} {Q : GKCoordinates B g}
  (r : GKCoordinates.CompactRestriction P Q)

theorem restriction_adjoint_point (p : B →ₐ[ℂ] ℂ) (x : g) :
    atPoint p Q.adjoint x = atPoint (p.comp r.coordinate.toAlgHom) P.adjoint x := by
  have he : Q.adjoint = corestrictRationalComodule r.coordinate.toCoalgHom P.adjoint :=
    TauCeti.Comodule.ext r.adjoint_eq
  rw [he]
  exact pairCoordinate_corestrict_atPoint r.coordinate P.adjoint p x

theorem restriction_tangent_inclusion (t : AlgebraicGroupLieAlgebra ℂ B) :
    Q.inclusion t = P.inclusion (coordinateTangentMap r.coordinate t) := by
  have h : coordinateTangentMap r.coordinate t = r.tangent t :=
    tangentFunctional_injective ((coordinateTangentMap_functional r.coordinate t).trans
      (r.tangent_eq t))
  rw [h,r.inclusion_eq] <;> rfl

end Restriction

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

theorem levi_adjoint_point (p : B →ₐ[ℂ] ℂ) (x : Q.l) :
    (atPoint p Q.leviPair.adjoint x).val =
      atPoint (p.comp Q.restriction.toAlgHom) P.adjoint x.val := by
  have u := OverIdentity.of_coaction Q.leviPair Q.ambientPair Q.l.incl
    Q.levi_inclusion Q.levi_adjoint
  exact (u.adjoint p x).trans (restriction_adjoint_point Q.compactPairRestriction p x.val)

theorem levi_tangent_inclusion (t : AlgebraicGroupLieAlgebra ℂ B) :
    (Q.leviPair.inclusion t).val = P.inclusion (coordinateTangentMap Q.restriction t) :=
  (DFunLike.congr_fun Q.levi_inclusion t).trans
    (restriction_tangent_inclusion Q.compactPairRestriction t)

namespace NestedNormalizedParabolicData

variable (N : NestedNormalizedParabolicData R Q)

theorem compact_surjective : Function.Surjective N.relative.compact.coordinate := by
  intro y
  obtain ⟨x,rfl⟩ := R.restriction_surjective y
  exact ⟨Q.restriction x,DFunLike.congr_fun N.compact_eq x⟩

theorem levi_inclusion :
    OverIdentity R.leviPair N.relative.ambientPair (LieSubalgebra.inclusion N.levi_le) where
  tangent t := by
    apply Subtype.ext
    rw [restriction_tangent_inclusion N.relative.compact]
    change (R.leviPair.inclusion t).val =
      (Q.leviPair.inclusion (coordinateTangentMap N.relative.compact.coordinate t)).val
    rw [levi_tangent_inclusion,levi_tangent_inclusion,← N.compact_eq,
      coordinateTangentMap_comp] <;> rfl
  adjoint p x := by
    apply Subtype.ext
    rw [restriction_adjoint_point N.relative.compact]
    change (atPoint p R.leviPair.adjoint x).val =
      (atPoint (p.comp N.relative.compact.coordinate.toAlgHom) Q.leviPair.adjoint
        (LieSubalgebra.inclusion N.levi_le x)).val
    have he : (p.comp N.relative.compact.coordinate.toAlgHom).comp Q.restriction.toAlgHom =
        p.comp R.restriction.toAlgHom :=
      AlgHom.ext fun z ↦ congrArg p (DFunLike.congr_fun N.compact_eq z)
    rw [levi_adjoint_point,levi_adjoint_point,he] <;> rfl

end NestedNormalizedParabolicData
end ClassicalFPP.SectionFour
