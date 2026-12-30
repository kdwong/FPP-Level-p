import SharedGK.Modules.Basic
import AlgebraicFPP.NormalizedOrdinaryConstituent

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

open OrdinaryInduction
variable {B₀ l a : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B₀ l} [L.Presentation]
    (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : ClassicalFPP.Representations.{0} L)
    [AddCommGroup a] [Module ℂ a]
    (D₀ : OrdinaryInduction.SplitData T a) (ν₀ ξ : Module.Dual ℂ a)
    (hspan : T.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : T.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)

local notation "par" => T.parabolicData.parabolic
local notation:max "indAt" t:arg => ((T.parameterFunctor (D₀.character (ν₀ + t • ξ)) hP).obj Z)
local notation "baseInd" => ((T.parameterFunctor (D₀.character ν₀) hP).obj Z)
local notation "atOne" => (T.parameterEvaluation hP (D₀.character ν₀) Z)
local notation "ζ₀" => (splitMotion T D₀ ξ hspan hi)

include hspan hi in
/-- One may fix the given normalization at the initial parameter.
No assertion about continuous choices of Hermitian forms is required. -/
theorem normalize_deformation
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (J : Ray → HC.{0} R.pair)
    (hJ : ∀ t, Simple (J t)) (hsub : ∀ t, GK.IsSubquotient (J t).obj (indAt (t.val : ℂ)))
    (μ : CompactType A₀) (hμ : ∀ t, μ.Occurs (inCoordinates R (J t)).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (H₀ : (inCoordinates (P := P) R (J zeroRay)).InvariantHermitianForm γ)
    (hp : ∀ v ∈ μ.isotypic (inCoordinates R (J zeroRay)).coaction,
      v ≠ 0 → 0 < (H₀.toForm v v).re)
    (hD3 : ∀ t : Ray, t ≠ zeroRay →
      ∃ G : (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ, G.toForm.Nondegenerate) :
    ∃ H : ∀ t, (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ,
      H zeroRay = H₀ ∧ ∀ t, ∀ v ∈ μ.isotypic (inCoordinates R (J t)).coaction,
        v ≠ 0 → 0 < ((H t).toForm v v).re := by
  classical
  have hf (t : Ray) (ht : t ≠ zeroRay) :=
    ordinary_positive_choice K T hP Z D₀ ν₀ ξ hspan hi hreal μ hm (t.val : ℂ) (J t)
      (hJ t) (hsub t) (hμ t) (hD3 t ht)
  let H (t : Ray) : (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ :=
    if ht : t = zeroRay then ht.symm ▸ H₀ else (hf t ht).choose
  have he : H zeroRay = H₀ := by simp [H]
  refine ⟨H,he,fun t ↦ ?_⟩
  by_cases h : t = zeroRay
  · subst t
    rw [he]
    exact hp
  · rw [show H t = (hf t h).choose from dif_neg h]
    exact (hf t h).choose_spec

end ClassicalFPP.SectionThree
