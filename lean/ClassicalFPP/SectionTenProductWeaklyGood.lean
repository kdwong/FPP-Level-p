import SharedGK.RationalRepresentations.SmallPresentation
import AlgebraicFPP.HCRealization
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.SectionTenProductCohomology
import ClassicalFPP.SectionTenCompactStabilizer
import ClassicalFPP.SectionTenExtendedCharacter
import ClassicalFPP.SectionTenProductAdmissibility

/-! Weakly good cohomological induction with a fixed exterior factor. -/
noncomputable section
open Langlands.HarishChandra LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem ABPTV

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [ρ : R.pairCoordinates.Presentation]
  {P : CartanPair A g} [ρ₁ : P.pairCoordinates.Presentation]
  {S : CartanPair B h} [ρ₂ : S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


namespace RealFactors
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℂ I]
  (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I) [Q.ambientPair.Presentation]
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "T" => cartan F.e Q.C D
local notation "C₀" => positive F.e Q.C D
local notation "z₀" => grading F.e Q.C D Q.grading 0


variable {J : Type} [CommRing J] [HopfAlgebra ℂ J]
  (f : (ℂ ⊗[ℝ] U) →ₐc[ℂ] J) (hs : Function.Surjective f)
  (hf : RingHom.ker f.toAlgHom.toRingHom =
    rationalStabilizerIdeal R.adjoint.coact (grading F.e Q.C D Q.grading 0).val)

local notation "Q₀" => F.extend Q D f hs hf
local notation "W₀" => join F.e Q.C D

/-- The infinitesimal character of any module identified with the
external tensor product by an equivariant linear surjection. -/
def ProductParameter (Q' : ProperThetaStableParabolic R J) (a : ParabolicFactors F Q Q')
    (X : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)
    (ξ : Module.Dual ℂ Q'.C.h) : Prop :=
  ∀ [T' : Q'.ambientPair.Presentation] (W : Representations.{0} Q'.leviPair) (j : X.V ⊗[ℂ] Y.V →ₗ[ℂ] W.V), Function.Surjective j →
    (∀ x y v w, j (X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action y w) =
      W.action (a.leviEquiv.symm (x,y)) (j (v ⊗ₜ[ℂ] w))) →
    Q'.HasLeviInfinitesimalCharacter W ξ

include hs hf in
/-- Extension by the full second group retains the normalized infinitesimal
character on the product module. The weak inequalities do not depend on the
infinitesimal character of that second group. -/
theorem exists_extended_data
    (X : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)
    (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (hμ : Q.HasLeviInfinitesimalCharacter X μ)
    (hν : HasInfinitesimalCharacter Y.action (D.centralCharacter ν))
    (hr : ∀ α, 0 ≤ Q.shiftedPairing μ α) :
    ∃ (Q' : ProperThetaStableParabolic R J) (a : ParabolicFactors F Q Q')
        (ξ : Module.Dual ℂ Q'.C.h), Q'.restriction = f ∧
      (∀ γ, 0 ≤ Q'.shiftedPairing ξ γ) ∧
      F.ProductParameter Q Q' a X Y ξ := by
  refine ⟨F.extend Q D f hs hf,F.factors Q D f hs hf,join F.e Q.C D (μ,ν),rfl,
    F.extend_range Q D f hs hf μ ν hr,?_⟩
  intro T' Z j hj hj'
  exact F.extend_character Q D f hs hf X Y Z j hj hj' μ ν hμ hν

end RealFactors

open RationalComodule
variable (F : RealFactors R P S)


namespace CompactFactors
open CategoryTheory WithConv
variable {F} (b : CompactFactors F) (hU : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U))
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "f" => productRestriction (CompactFactors.a b) (ProperThetaStableParabolic.restriction Q)
local notation "hS" => productRestriction_surjective (CompactFactors.a b) (ProperThetaStableParabolic.restriction Q)
  (ProperThetaStableParabolic.restriction_surjective Q)
local notation "t" => grading F.e Q.C D Q.grading 0

local notation "T" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hI : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I)) (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (hT : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)

theorem product_data (ff : (ℂ ⊗[ℝ] U) →ₐc[ℂ] (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
    (hs : Function.Surjective ff) (hf : RingHom.ker ff.toAlgHom.toRingHom =
      rationalStabilizerIdeal R.adjoint.coact (grading F.e Q.C D Q.grading 0).val) (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (hμ : Q.HasLeviInfinitesimalCharacter Z μ)
    (hν : HasInfinitesimalCharacter Y.action (D.centralCharacter ν))
    (hr : ∀ α, 0 ≤ Q.shiftedPairing μ α) :
    ∃ (Q' : ProperThetaStableParabolic R (T)) (a : ParabolicFactors F Q Q')
        (ξ : Module.Dual ℂ Q'.C.h), Q'.restriction = ff ∧
      (∀ γ, 0 ≤ Q'.shiftedPairing ξ γ) ∧
      RealFactors.ProductParameter (I := ℂ ⊗[ℝ] I) (J := (T)) (R := R) (P := P) (S := S) F Q Q' a Z Y ξ :=
  RealFactors.exists_extended_data (I := ℂ ⊗[ℝ] I) (J := (T)) (R := R) (P := P) (S := S) F Q D ff hs hf Z Y μ ν hμ hν hr

section
variable (Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) [Q'.ambientPair.Presentation] (a : ParabolicFactors F Q Q')
  (hres : Q'.restriction = productRestriction b.a Q.restriction)
local notation "v₀" => ParabolicFactors.levi_pair a (CompactFactors.ambient b Q Q' hres)
local notation "W" => Identifies.pull (v₀) hT (productPairTensor Q.leviPair S.pairCoordinates hT Z Y)

include hT hres in
theorem product_character (ξ : Module.Dual ℂ Q'.C.h)
    (hc : RealFactors.ProductParameter (I := ℂ ⊗[ℝ] I) (J := (T)) (R := R) (P := P) (S := S) F Q Q' a Z Y ξ) :
    Q'.HasLeviInfinitesimalCharacter (W) ξ :=
  hc (W) LinearMap.id Function.surjective_id ((v₀).tensor_action hT hT Z Y)

end

include hA hB hI hb hT in
/-- A proper weakly good realization in one factor gives a proper
weakly good realization of the exterior product. No regularity of
either parameter is needed. -/
theorem weakly_good
    (X : HC.{0} ρ.pair)
    (X₁ : Representations.{0} P.pairCoordinates)
    (e : X.obj ≅ b.identify.pull hU
      (productPairTensor P.pairCoordinates S.pairCoordinates hJ X₁ Y))
    (hZ : Z.IsHarishChandra) (hY : Y.IsHarishChandra) (iZ : Z.IsIrreducible)
    (iY : Y.IsIrreducible) (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (hμ : Q.HasLeviInfinitesimalCharacter Z μ)
    (hν : HasInfinitesimalCharacter Y.action (D.centralCharacter ν))
    (hr : ∀ α, 0 ≤ Q.shiftedPairing μ α)
    (hi : Q.IsCohomologicallyInduced Q.degree Z X₁) :
    HasProperWeaklyGoodRangeRealization (P := R) ρ X := by
  have hd := product_data (F := F) Q D Z Y (f) (hS) (b.restriction_kernel hU Q D) μ ν hμ hν hr
  obtain ⟨Q',a,ξ,hres,hg,hc⟩ := hd
  have hred : IsLinearlyReductive.{0} (T) :=
    (productPresentation Q.ambientPair S.pairCoordinates).linearReductivity
  letI := ABPTV.leviGroupPresentation Q' hred
  let v₀ := a.levi_pair (b.ambient Q Q' hres)
  let W := v₀.pull hT (productPairTensor Q.leviPair S.pairCoordinates hT Z Y)
  have hp : W.IsHarishChandra ∧ W.IsIrreducible := v₀.tensor_simple hT hT Z Y hI hB hZ hY iZ iY
  have hχ := b.product_character Q hT Z Y Q' a hres ξ hc
  have hi' := b.cohomological Q Q' hres hA hB hI hU hJ hT hb a X₁ Y
    (Y.admissible hY) Z μ hμ hi
  let U₀ : HC.{0} Q'.leviPresentation.pair := ⟨W,W.isHC_iff.mpr hp.1⟩
  have hu : Simple U₀ := (inCoordinates_simple (P := Q'.leviPair) Q'.leviPresentation U₀).mpr hp.2
  refine ⟨(T),inferInstance,inferInstance,Q',ABPTV.leviGroupPresentation Q' hred,U₀,ξ,hu,hχ,hg,?_⟩
  obtain ⟨d⟩ := (Q'.isCohomologicallyInduced_iff_nonempty_iso_right _ _ _).mp hi'
  exact ⟨e ≪≫ d⟩

end CompactFactors
end ClassicalFPP.SectionTen
