import AlgebraicFPP.AffineTransport
import AlgebraicFPP.AffineOrdinaryInduction

/-! Affine dependence in the compact picture at an arbitrary base point. -/

noncomputable section

open CategoryTheory Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{u} L)

local notation "p" => N.parabolicData.parabolic

variable {a : Type u} [AddCommGroup a] [Module ℂ a]

/-- The compact transport may be chosen to be the identity at the
base parameter. Its constant infinitesimal action is then the given
action, so that specialization recovers the prescribed module. -/
theorem hasAffineMotion_of_compact_along
    (S : SplitData N a) (z : Module.Dual ℂ a)
    (hspan : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ Y : p, Y.val ∈ P.inclusion.range →
      Y ∈ N.parabolicData.parabolicPair.inclusion.range)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hd : ∀ (t : ℂ) (Y : p),
      (χ t).differential Y - (χ 0).differential Y = t * z (S.projection Y))
    (hc : N.CompactAlong hP Z χ) :
    ((N.parameterFunctor (χ 0) hP).obj Z).HasAffineMotion
      (fun t ↦ (N.parameterFunctor (χ t) hP).obj Z) := by
  let M := fun t ↦ (N.parameterFunctor (χ t) hP).obj Z
  let ev := fun t ↦ N.parameterEvaluation hP (χ t) Z
  obtain ⟨E, hE, he, hu⟩ := hc
  have he' (t : ℂ) (x : (M 0).V) : ev t (E t x) = ev 0 x :=
    LinearMap.congr_fun (he t) x
  have h₀ (x : (M 0).V) : E 0 x = x := by
    have h := hu 0 LinearMap.id (by rw [LinearMap.rTensor_id, LinearMap.id_comp,
      LinearMap.comp_id]) (LinearMap.comp_id _)
    exact LinearMap.congr_fun h.symm x
  obtain ⟨ζ, ⟨hp, hζ⟩, _⟩ := N.exists_splitDifferentialExtension S z hspan hi
  have hχ (t : ℂ) (Y : p) :
      (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val :=
    (hd t Y).trans (congrArg (t * ·) (hp Y).symm)
  let π := N.parameterTransportedAction hP Z χ E
  have act (t : ℂ) (Y : g) (x : (M 0).V) :
      E t (π t Y x) = (M t).action Y (E t x) :=
    (E t).apply_symm_apply _
  refine ⟨E, fun Y ↦ π 1 Y - π 0 Y, hE, ?_⟩
  intro t Y x
  have ha : π 0 Y x = (M 0).action Y x := by
    simpa only [h₀] using act 0 Y x
  have hb : π t Y x = π 0 Y x + t • (π 1 Y x - π 0 Y x) :=
    N.parameterTransportedAction_affine hP Z hspan κ hκ χ E hE he' ζ hζ hχ t Y x
  change E t ((M 0).action Y x + t • (π 1 Y x - π 0 Y x)) = (M t).action Y (E t x)
  rw [← ha, ← hb, act]

end ClassicalFPP.OrdinaryInduction.NormalizedData
