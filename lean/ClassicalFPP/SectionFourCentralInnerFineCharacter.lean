import ClassicalFPP.OrdinaryInnerFineCharacter
import ClassicalFPP.SectionFourOrdinaryFactorExponents
import ClassicalFPP.SectionFourOriginalLeviCenterFixed

/-! The infinitesimal character of the inner quotient for the central symplectic datum. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open OrdinaryInduction

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The opposite Cartan evaluation gives the infinitesimal character on
the target of the specified inner surjection. The original content
Levi's compact adjoint coaction fixes its full enveloping centre. -/
theorem centralOriginalInnerFineQuotient_character
    {O T : Type} [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
    (J : SRV.InductionGeometry (G) O T)
    (γ : Representations.{0} J.cartanPair) (hγ : IsFineAt γ ((G).lambda - (G).rhoU))
    (ν : Module.Dual ℂ (G).splitSpace)
    {X : Representations.{0} (Q).leviPair} (q : J.data.innerPrincipal γ ν ⟶ X)
    (hq : Function.Surjective (Representations.linearMap q)) :
    ∃ π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (G).cartan,
      (∀ z : Subalgebra.center ℂ (U (Q).l),
        z.val - TauCeti.UniversalEnvelopingAlgebra.map ℂ
          (LieSubalgebra.inclusion (G).cartan_le_levi) (π z) ∈
          Submodule.span ℂ {v : U (Q).l |
            ∃ (x : (positiveRootSubalgebra (G).cartan J.ordinaryGrading).comap (Q).l.incl)
              (w : U (Q).l), v = UniversalEnvelopingAlgebra.ι ℂ (x : (Q).l) * w}) ∧
      HasInfinitesimalCharacter X.action
        ((cartanEnvelopingEvaluation
          (J.innerFineParameter ν + (1 / 2 : ℂ) • ∑ β ∈ J.innerRadicalRoots, β.1.toLinear)).comp π) :=
  J.innerFineQuotient_hasInfinitesimalCharacter γ hγ ν
    (originalGradedLevi_envelopingCenter_fixed n (signedContent μ) (Q).levi_preservesBracket) q hq

local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "coord" => centralCommonCartanCoordinates s hs

/-- Restoring the outer nilradical half-sum to the normalized inner
parameter gives the two infinitesimal coordinates of the same discrete
plane and the same continuous twist. -/
theorem centralOriginalInnerFineParameter_restored_plane
    (J : SRV.InductionGeometry (G) O T) (ν : Module.Dual ℂ (G).splitSpace)
    (q : Fin (n - s)) (hq : q.val < s) :
    let a := centralSplitAxisRepresentative s q
    let t := (centralSignSplitCoordinate hs hpos μ hμ hlen hform ν q).re / 2
    let Λ := J.innerFineParameter ν + (G).rhoU
    (Λ ((coord).symm (Pi.single a 1))).re = t + 1 / 2 ∧
      (Λ ((coord).symm (Pi.single a.rev 1))).re = t - 1 / 2 := by
  have hΛ : J.innerFineParameter ν + (G).rhoU =
      (G).lambda + ν.comp (J.splitProjection.comp (G).cartan.incl.toLinearMap) := by
    unfold SRV.InductionGeometry.innerFineParameter
    abel
  dsimp only
  rw [hΛ]
  exact (centralOrdinaryPlane_parameter_coordinates hs hpos μ hμ hlen hform J ν q hq).2

end ClassicalFPP.SectionFour
