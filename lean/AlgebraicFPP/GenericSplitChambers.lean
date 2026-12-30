import AlgebraicFPP.AngularSplitRealization
import AlgebraicFPP.GenericParameterLifts
import AlgebraicFPP.GenericOppositeOrder

/-! Change of chamber between split principal series at arbitrary parameters. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
open CategoryTheory Langlands.HarishChandra ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open ClassicalFPP.SectionThree Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For two real parabolics, the two compact pictures vary affinely.
It suffices that their infinitesimal parameters vary surjectively in a
common vector space and that the representations agree at generic points. -/
private theorem compare_split_parameters
    {A g B l B' l' a b E : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l'] [LieAlgebra ℂ l']
    {L : GKCoordinates B l} [L.Presentation] {L' : GKCoordinates B' l'} [L'.Presentation]
    [AddCommGroup a] [Module ℂ a] [AddCommGroup b] [Module ℂ b] [AddCommGroup E] [Module ℂ E]
    (K : CompactRealization A)
    (N : NormalizedData P.pairCoordinates L) (N' : NormalizedData P.pairCoordinates L')
    (S : SplitData N a) (S' : SplitData N' b)
    (Z : Representations.{0} L) (Z' : Representations.{0} L')
    (f : Module.Dual ℂ a →ₗ[ℂ] E) (g' : Module.Dual ℂ b →ₗ[ℂ] E)
    (ν : Module.Dual ℂ a) (ν' : Module.Dual ℂ b) (hν : f ν = g' ν')
    (hf : Function.Surjective f) (hg : Function.Surjective g')
    (hs : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ht : N'.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hj : ∀ x : N'.parabolicData.parabolic, x.val ∈ P.k → x ∈ N'.parabolicData.parabolicPair.inclusion.range)
    (he : Generic (fun μ ↦ ∀ x y, f x = μ → g' y = μ →
      Nonempty ((N.parameterFunctor (S.character x) P.preservesBracket).obj Z ≅
        (N'.parameterFunctor (S'.character y) P.preservesBracket).obj Z'))) :
    GenericOrder ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z)
      ((N'.parameterFunctor (S'.character ν') P.preservesBracket).obj Z') :=
  GenericOrder.of_generic_lifts (P := P.pairCoordinates)
    (fun x ↦ (N.parameterFunctor (S.character x) P.preservesBracket).obj Z)
    (fun y ↦ (N'.parameterFunctor (S'.character y) P.preservesBracket).obj Z')
    f g' ν ν' hν hf hg (N.split_affine_motion Z K S ν hs hi)
      (N'.split_affine_motion Z' K S' ν' ht hj) he

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
set_option Elab.async false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 3400
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  splitInduction regularSplitData
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  [ρP : P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

local notation "N" => splitInduction P H K hP hr hp
local notation "p" => (N).parabolicData.parabolic
local notation "π₀" => (N).parabolicData.projection
local notation "S" => regularSplitData P H K hP hr hp C hc
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M


open OrdinaryInduction.Angular

variable (F : Representations.{0} (splitLevi P H))
local notation "I" μ:max => ((N).parameterFunctor ((S).character μ) P.preservesBracket).obj F
local notation "v" => splitVariation P H C hc

open SectionThree
variable (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0)
    (hr' : complexificationConjugation g (U : ℂ ⊗[ℝ] g) = U.val)
    (hp' : complexificationLieEquiv P.theta (U : ℂ ⊗[ℝ] g) = -U.val)
    [(splitLevi P U.val).Presentation] (F' : Representations.{0} (splitLevi P U.val))
    (e : F.V ≃ₗ[ℂ] F'.V)

local notation "D" => reorient C U hu
local notation "N₁" => splitInduction P U.val K hP hr' hp'
local notation "S₁" => regularSplitData P U.val K hP hr' hp' (D) rfl
local notation "u₁" => rationalStabilizerRestriction P.adjoint U.val
local notation "v₁" => splitVariation P U.val (D) rfl
local notation "a₁" => splitQuotient (splitLevi P U.val)
local notation "I₁" μ:max => ((N₁).parameterFunctor ((S₁).character μ) P.preservesBracket).obj F'

include hr' hp' in
/-- Generic isomorphism for two gradings of the same split Cartan.
The inducing compact spaces may have different presentations. -/
theorem generic_split_chambers
    (hs : ∀ Y : C.h, (θ) Y.val = -Y.val)
    (hF : ∀ X w, F.action X w = 0) (hF' : ∀ X w, F'.action X w = 0)
    (he : Identifies (u).toAlgHom F.coaction (u₁).toAlgHom F'.coaction e) :
    Generic (fun μ : Module.Dual ℂ C.h ↦ ∀ x y, (v) x = μ → (v₁) y = μ →
      Nonempty ((I x) ≅ (I₁ y))) := by
  have hK : Nonempty K.K := Nonempty.intro (1 : K.K)
  letI : ConnectedSpace K.K := @ConnectedSpace.mk K.K K.top inferInstance hK
  let h := cartanEquivariant_of_connected (P := P) K.connected
  have hg := angular_roots P H K hr hp C hc h hs
  apply (generic_reoriented_iso C U hu P.pairCoordinates (u).toAlgHom F.coaction
    (u₁).toAlgHom F'.coaction e (stabilizer_same_image P H K C hc U hu) he hg).mono
  intro μ hμ x y hx hy
  have hf := represents_principal P H K hP hr hp C hc F hF x
  have hf' := represents_principal P U.val K hP hr' hp' (D) rfl F' hF' y
  rw [hx] at hf
  rw [hy] at hf'
  exact hμ _ _ _ _ hf hf'

include hr' hp' in
/-- Change of a prescribed order, including a singular inducing
parameter. The hypothesis on the infinitesimal stabilizer is imposed
on the grading, independently of the two inducing parameters. -/
theorem genericOrder_of_split_chambers
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : ∀ X w, F.action X w = 0) (hF' : ∀ X w, F'.action X w = 0)
    (he : Identifies (u).toAlgHom F.coaction (u₁).toAlgHom F'.coaction e)
    (ν : Module.Dual ℂ (a)) (ν' : Module.Dual ℂ (a₁)) (hν : (v) ν = (v₁) ν') :
    GenericOrder (I ν) (I₁ ν') := by
  have hs := split_cartan_neg_of_centralizer P H hp C hc hz
  exact NormalizedData.compare_split_parameters
    (P := P) (L := splitLevi P H) (L' := splitLevi P U.val)
    («a» := a) (b := a₁) (E := Module.Dual ℂ C.h)
    K (N) (N₁) (S) (S₁) F F' (v) (v₁) ν ν' hν
    (splitVariation_surjective P H C hc hs) (splitVariation_surjective P U.val (D) rfl hs)
    (split_induction_sum P H K hP hr hp) (split_induction_tangent P H K hP hr hp)
    (split_induction_sum P U.val K hP hr' hp') (split_induction_tangent P U.val K hP hr' hp')
    (generic_split_chambers P H K hP hr hp C hc F U hu hr' hp' F' e hs hF hF' he)

end ClassicalFPP.OrdinaryGrading
