import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.OrdinaryCompactAffineFamily

/-! The actual compact realization of normalized ordinary induction. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "ind" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "evalχ" χ:max => (N.parameterEvaluation P.preservesBracket χ Z)

/-- The real ray of the indicated normalized ordinary inductions. -/
def ordinaryRay (χ : ℂ → PairCharacter N.parabolicData.parabolicPair) (t : Ray) :
    Representations.{0} P.pairCoordinates :=
  ind (χ (t.val : ℂ))

/-- Compact reciprocity realizes the whole ray on one compact module.
The covector of the action is the prescribed split differential,
and the evaluation is the original inducing evaluation. -/
theorem ordinary_compact_action
    (hP : P.AdjointDefinedOverReal)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : ∀ t : ℂ, ((χ t).value : B) = 1)
    (ζ : Module.Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hχ : ∀ (t : ℂ) (x : p), (χ t).differential x - (χ 0).differential x = t * ζ x.val) :
    ∃ C : CompactAction κ (P.pairCoordinatesConjugation hP) (ordinaryRay N Z χ),
      C.ζ = ζ ∧ ∃ F : C.F ≃ₗ[ℂ] Z.V, ∀ (t : Ray) (x : (ind (χ 0)).V),
        F (C.ev x) = (evalχ (χ (t.val : ℂ))) (C.E t x) := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun a b h ↦ hκ a b fun k ↦ h _
  have hsum : (p).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hζ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) : ζ (P.pairCoordinates.inclusion D) = 0 :=
    hk ⟨P.inclusion D, by change P.inclusion D ∈ complexifiedLieSubalgebra (fixedLieSubalgebra P.theta); rw [← P.range_eq_fixed]; exact ⟨D, rfl⟩⟩
  obtain ⟨E, hE, he, _, hd⟩ := N.exists_parameterCompactAffineFamily P.preservesBracket Z
    hsum κ hκ χ hc (fun t _ _ _ c ↦ P.ordinaryParameterEvaluation_bijective M N hA hspan
      hinter (χ t) Z c) ζ hζ hχ
  let π := N.parameterTransportedAction P.preservesBracket Z χ E
  let e (t : ℂ) : (compactAt κ (ind (χ 0))).Equiv (compactAt κ (ind (χ t))) :=
    Representation.Equiv.mk (E t) (fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (κ k).ofConv (E t).toLinearMap (hE t) x).symm)
  let C : CompactAction κ (P.pairCoordinatesConjugation hP) (ordinaryRay N Z χ) :=
    { E := fun t ↦ e t.val
      π := fun t ↦ π t.val
      intertwines := fun t X x ↦ (E (t.val : ℂ)).apply_symm_apply
        ((ind (χ (t.val : ℂ))).action X (E (t.val : ℂ) x))
      F := Z.V
      ev := evalχ (χ 0)
      separates := N.parameterEvaluation_separating_compact_translates
        P.preservesBracket Z hsum κ hκ (χ 0)
      ζ := ζ
      real := hr
      evaluation := fun t ↦ hd (t.val : ℂ) }
  exact ⟨C, rfl, LinearEquiv.refl ℂ Z.V, fun t x ↦ (he (t.val : ℂ) x).symm⟩

end ClassicalFPP.SectionSix
