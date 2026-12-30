import AlgebraicFPP.Symplectic.TranslatedPresentation
import AlgebraicFPP.Symplectic.CoordinateParabolic

/-! A change of the coordinate algebra of the compact Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B C g : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (a : B ≃ₐc[ℂ] C)

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] A

/-- The grading, the Lie subalgebras, and the Lie projection remain
fixed under an isomorphism of coordinate algebras of the compact Levi. -/
def translated : ProperThetaStableParabolic P C where
  C := Q.C
  grading := Q.grading
  imaginary_compact := Q.imaginary_compact
  grading_real := Q.grading_real
  adapted := Q.adapted
  q := Q.q
  l := Q.l
  parabolic_space := Q.parabolic_space
  levi_space := Q.levi_space
  proper := Q.proper
  theta_stable := Q.theta_stable
  cartan_le_levi := Q.cartan_le_levi
  levi_le_parabolic := Q.levi_le_parabolic
  projection := Q.projection
  projection_levis := Q.projection_levis
  projection_kernel := Q.projection_kernel
  restriction := a.toBialgHom.comp Q.restriction
  restriction_surjective := a.surjective.comp Q.restriction_surjective
  restriction_kernel := by
    rw [← Q.restriction_kernel]
    apply Ideal.ext
    intro x
    change a (Q.restriction x) = 0 ↔ Q.restriction x = 0
    exact map_eq_zero_iff a a.injective
  compactInclusion := Q.compactInclusion.comp (coordinateTangentMap a.toBialgHom)
  compact_differential D := by
    rw [LieHom.comp_apply,Q.compact_differential,coordinateTangentMap_functional] <;> rfl
  ambientPair := ABPTV.translatedPair Q.ambientPair a
  parabolicPair := ABPTV.translatedPair Q.parabolicPair a
  leviPair := ABPTV.translatedPair Q.leviPair a
  ambient_inclusion := by
    change Q.ambientPair.inclusion.comp (coordinateTangentMap a.toBialgHom) = _
    rw [Q.ambient_inclusion] <;> rfl
  ambient_adjoint := by
    change corestrictRationalComodule a.toBialgHom.toCoalgHom Q.ambientPair.adjoint = _
    rw [Q.ambient_adjoint]
    apply TauCeti.Comodule.ext
    letI := P.adjoint
    exact (corestrictCoact_comp Q.restriction.toCoalgHom a.toBialgHom.toCoalgHom).symm
  parabolic_inclusion := LieHom.ext fun D ↦
    DFunLike.congr_fun Q.parabolic_inclusion (coordinateTangentMap a.toBialgHom D)
  levi_inclusion := LieHom.ext fun D ↦
    DFunLike.congr_fun Q.levi_inclusion (coordinateTangentMap a.toBialgHom D)
  parabolic_adjoint := corestrict_linear a Q.parabolicPair.adjoint Q.ambientPair.adjoint
    Q.q.incl.toLinearMap Q.parabolic_adjoint
  levi_adjoint := corestrict_linear a Q.leviPair.adjoint Q.ambientPair.adjoint
    Q.l.incl.toLinearMap Q.levi_adjoint
  radicalCoaction := corestrictRationalComodule a.toBialgHom.toCoalgHom Q.radicalCoaction
  radical_adjoint := corestrict_linear a Q.radicalCoaction Q.ambientPair.adjoint
    Q.u.incl.toLinearMap Q.radical_adjoint
  radicalAction := Q.radicalAction
  radical_lie := Q.radical_lie

instance translatedPresentation : (Q.translated a).ambientPair.Presentation :=
  (inferInstance : Q.ambientPair.Presentation).translated a

/-- In the reverse direction the compact restriction changes by the
inverse map. The other group map and all Lie maps are identities. -/
def translation : ParabolicCoordinates (Q.translated a) Q where
  group := BialgEquiv.refl ℂ (K)
  subgroup := a.symm
  lie := LieEquiv.refl
  levi := LieEquiv.refl
  parabolic := LieEquiv.refl
  radical := LinearEquiv.refl ℂ Q.u
  full := by
    constructor
    · intro D
      change P.inclusion D =
        P.inclusion (coordinateTangentMap (BialgHom.id ℂ (K)) D)
      rw [coordinateTangentMap_id] <;> rfl
    · intro k x
      rfl
  square := DFunLike.ext _ _ fun x ↦ a.symm_apply_apply (Q.restriction x)
  levi_eq _ := rfl
  parabolic_eq _ := rfl
  radical_eq _ := rfl

end ClassicalFPP.ProperThetaStableParabolic
