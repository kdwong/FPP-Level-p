import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.PlaneEvenFrobenius
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.OrdinaryOppositeTransport

/-! Compact reciprocity for the full determinant group and its tests. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open TauCeti.Comodule

variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (ν : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} M)
    (hν : ν.value.val = 1) (h : N.MeetsCompact)
    {K H : Type} [Group K] [Group H]
    (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun t ↦ (κ t).ofConv)
    (η : H →* WithConv (A →ₐ[ℂ] ℂ))
    (hη : SeparatingPointFamily fun t ↦ (η t).ofConv)
    (j : K →* H) (hj : ∀ k, (η (j k)).ofConv =
      (κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
local notation "S" => (N.parameterFunctor ν hb).obj Z
local notation "ev" => N.parameterEvaluation hb ν Z
local notation "r" => N.parabolicData.compact.coordinate

include h hk hj hν in
theorem full_evaluation {F : Type} [AddCommGroup F] [Module ℂ F] (a : TauCeti.Comodule ℂ A F) :
    FullFrobenius j ((pointRepresentation Z.coaction).comp κ)
      ((pointRepresentation (S).coaction).comp η) (ev) ((pointRepresentation a).comp η) := by
  let _ := a
  let _ := (S).coaction
  let _ := Z.coaction
  let d : TauCeti.Comodule ℂ B F := corestrictRationalComodule (r).toCoalgHom a
  let _ := d
  intro f hf
  have hf' : ∀ k v, f (atPoint (κ k).ofConv d v) = atPoint (κ k).ofConv Z.coaction (f v) := by
    intro k v
    rw [pairCoordinate_corestrict_atPoint,← hj k]
    exact hf k v
  let u : Hom ℂ B F Z.V :=
    ⟨f,colinear_of_separatingPoints _ hk (c := d) (d := Z.coaction) f hf'⟩
  obtain ⟨b,hb'⟩ := (N.parameterEvaluationFixedFibre_bijective hb ν Z a hν
    (N.compactEvaluation_bijective hb ν Z h.1 h.2 a)).2 u
  refine ⟨b.toLinearMap,fun k v ↦ ?_,fun v ↦ ?_⟩
  · exact (atPoint_natural (η k).ofConv b.toLinearMap b.map_coact v).symm
  exact (N.parameterEvaluationFixedFibre_apply hb ν Z a hν b v).symm.trans (DFunLike.congr_fun hb' v)

include hj hν in
theorem evaluation_on_points (k : K) (v : (S).V) :
    (ev) (((pointRepresentation (S).coaction).comp η) (j k) v) =
      ((pointRepresentation Z.coaction).comp κ) k ((ev) v) := by
  let Y := pairCharacterTwist ν (N.inflationFunctor.obj Z)
  have he := (intertwinesRestriction_iff_inducingPoints hM.separates (r)
    N.parabolicData.parabolic.incl (X := (S)) (W := Y) (ev)).mp
      (N.parameterEvaluation_intertwinesRestriction hb ν Z)
  have hy : Y.coaction = Z.coaction := N.parameterFibre_coaction_eq ν Z hν
  have hp := he.2 (κ k).ofConv v
  rw [hy,← hj] at hp
  exact hp.symm

#print axioms full_evaluation
#print axioms evaluation_on_points
end ParityTensor
end ClassicalFPP.SectionSeven
