import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionAffineAction

noncomputable section

open CategoryTheory Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 275000
set_option Elab.async false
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

/-- The common compact realization of a parameter family relative
to a distinguished member. -/
def CompactAt {ι : Type*} (χ : ι → PairCharacter N.parabolicData.parabolicPair)
    (ν₀ : ι) : Prop :=
    let X (ν : ι) := (N.parameterFunctor (χ ν) hP).obj Z
    let e (ν : ι) := N.parameterEvaluation hP (χ ν) Z
    ∃ E : ∀ ν : ι, (X ν₀).V ≃ₗ[ℂ] (X ν).V,
      (∀ ν, (E ν).toLinearMap.rTensor A ∘ₗ (X ν₀).coact =
        (X ν).coact ∘ₗ (E ν).toLinearMap) ∧
      (∀ ν, (e ν).comp (E ν).toLinearMap = e ν₀) ∧
      ∀ (ν : ι) (F : (X ν₀).V →ₗ[ℂ] (X ν).V),
        F.rTensor A ∘ₗ (X ν₀).coact = (X ν).coact ∘ₗ F →
        (e ν).comp F = e ν₀ → F = (E ν).toLinearMap

/-- Evaluation at zero on an affine line. -/
abbrev CompactAlong (χ : ℂ → PairCharacter N.parabolicData.parabolicPair) : Prop :=
  N.CompactAt hP Z χ 0

/-- The transported Lie action and its first derivative on the inducing fibre. -/
def AffineAlong (S : SplitData N a) (z : Module.Dual ℂ a)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair) : Prop :=
    let X (t : ℂ) := (N.parameterFunctor (χ t) hP).obj Z
    let ev (t : ℂ) := (N).parameterEvaluation hP (χ t) Z
    ∃ E : ∀ t : ℂ, (X 0).V ≃ₗ[ℂ] (X t).V,
      (∀ t, (E t).toLinearMap.rTensor A ∘ₗ (X 0).coact = (X t).coact ∘ₗ (E t).toLinearMap) ∧
      (∀ t x, ev t (E t x) = ev 0 x) ∧
      ∃ ζ : Module.Dual ℂ g,
        (∀ Y : p, ζ Y.val = z ((S).projection Y)) ∧ (∀ D₀, ζ (P.inclusion D₀) = 0) ∧
        let π := (N).parameterTransportedAction hP Z χ E
        (∀ t Y x, π t Y x = π 0 Y x + t • (π 1 Y x - π 0 Y x)) ∧
        ∀ t Y x, ev 0 (π t Y x - π 0 Y x) = (t * ζ Y) • ev 0 x

/-- For any normalized pair, evaluation-preserving compact identifications
give an affine family whenever the differential varies along a split line. -/
theorem affine_from_compact_identification
    (S : SplitData N a) (z : Module.Dual ℂ a)
    (hspan : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ Y : p, Y.val ∈ P.inclusion.range →
      Y ∈ N.parabolicData.parabolicPair.inclusion.range)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hd : ∀ (t : ℂ) (Y : p),
      (χ t).differential Y - (χ 0).differential Y = t * z (S.projection Y))
    (hc : N.CompactAlong hP Z χ) : N.AffineAlong hP Z S z χ := by
  unfold CompactAlong CompactAt at hc
  unfold AffineAlong
  intro X ev
  obtain ⟨E,hE,hMe,_⟩ := hc
  have he (t : ℂ) (x : (X 0).V) : ev t (E t x) = ev 0 x :=
    LinearMap.congr_fun (hMe t) x
  obtain ⟨ζ,⟨hp,hζ⟩,_⟩ := N.exists_splitDifferentialExtension S z hspan hi
  have hχ (t : ℂ) (Y : p) : (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val :=
    (hd t Y).trans (congrArg (t * ·) (hp Y).symm)
  exact ⟨E,hE,he,ζ,hp,hζ,
    N.parameterTransportedAction_affine hP Z hspan κ hκ χ E hE he ζ hζ hχ,
    N.parameterTransportedAction_evaluation hP Z hspan χ E hE he ζ hζ hχ⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
