import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.SectionTenSubgroup
import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.WeaklyGoodRealization

/-! Transport of the compact Levi as a grading stabilizer. -/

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

theorem fixes_iff (R : ProperThetaStableParabolic P I) (p : K →ₐ[ℂ] ℂ) :
    RingHom.ker R.restriction.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      atPoint p P.adjoint R.grading.val = R.grading.val := by
  rw [R.restriction_kernel]
  exact rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint R.grading.val p

include u in
theorem restriction_factor (R : ProperThetaStableParabolic P I)
    (U : ProperThetaStableParabolic S J) (hJ : AlgebraicPointsSeparate J)
    (hg : j U.grading.val = R.grading.val) :
    ∃ b : I →ₐc[ℂ] J, b.comp R.restriction = U.restriction.comp a.toBialgHom := by
  apply bialgebra_factor _ R.restriction_surjective
  intro x hx
  change R.restriction x = 0 at hx
  change U.restriction (a x) = 0
  apply hJ
  intro p
  let q := p.comp U.restriction.toAlgHom
  have he : atPoint q S.adjoint U.grading.val = U.grading.val := by
    apply (fixes_iff U q).mp
    intro y hy
    change U.restriction y = 0 at hy
    change p (U.restriction y) = 0
    rw [hy,map_zero]
  have hf : atPoint (q.comp a.toBialgHom.toAlgHom) P.adjoint R.grading.val =
      R.grading.val := by
    rw [← hg,← u.adjoint,he]
  rw [map_zero]
  exact (fixes_iff R _).mpr hf hx

include u in
/-- An isomorphism carrying the grading into the grading descends to
the quotient Hopf algebras defining the respective compact stabilizers. -/
theorem restriction_equiv (R : ProperThetaStableParabolic P I)
    (U : ProperThetaStableParabolic S J) (hI : AlgebraicPointsSeparate I)
    (hJ : AlgebraicPointsSeparate J) (hg : j U.grading.val = R.grading.val) :
    ∃ b : I ≃ₐc[ℂ] J, b.toBialgHom.comp R.restriction =
      U.restriction.comp a.toBialgHom := by
  obtain ⟨b,hb⟩ := restriction_factor u R U hJ hg
  obtain ⟨c,hc⟩ := restriction_factor u.reverse U R hI (j.symm_apply_eq.mpr hg.symm)
  have hb' (x : K) : b (R.restriction x) = U.restriction (a x) :=
    DFunLike.congr_fun hb x
  have hc' (x : L) : c (U.restriction x) = R.restriction (a.symm x) :=
    DFunLike.congr_fun hc x
  have h₁ : c.comp b = BialgHom.id ℂ I := by
    apply DFunLike.ext
    intro y
    obtain ⟨x,rfl⟩ := R.restriction_surjective y
    change c (b (R.restriction x)) = R.restriction x
    rw [hb',hc',a.symm_apply_apply]
  have h₂ : b.comp c = BialgHom.id ℂ J := by
    apply DFunLike.ext
    intro y
    obtain ⟨x,rfl⟩ := U.restriction_surjective y
    change b (c (U.restriction x)) = U.restriction x
    rw [hc',hb',a.apply_symm_apply]
  exact ⟨BialgEquiv.ofBialgHom b c h₂ h₁,hb⟩

end ParabolicCoordinates
end ClassicalFPP
