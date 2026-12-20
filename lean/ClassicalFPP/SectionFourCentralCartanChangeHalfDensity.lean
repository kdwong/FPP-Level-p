import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.SectionFourCentralCartanChangeCentre
import Mathlib.Algebra.Lie.Character

/-! The outer nilradical half-density in the native and mixed Cartans. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

universe a g

private theorem leviCharacter_apply_of_envelopingCentreFixed
    {A B : Type a} {g₀ : Type g} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A g₀}
    (Q₀ : ProperThetaStableParabolic P B)
    (E : Q₀.l ≃ₗ⁅ℂ⁆ Q₀.l)
    (hE : ∀ z : Subalgebra.center ℂ (U Q₀.l), inc E.toLieHom z.val = z.val)
    (χ : LieCharacter ℂ Q₀.l) (x : Q₀.l) : χ (E x) = χ x := by
  let χE : LieCharacter ℂ Q₀.l := χ.comp E.toLieHom
  have hc (z : Q₀.leviCenter) : χE z.val = χ z.val := by
    let zU : Subalgebra.center ℂ (U Q₀.l) := ⟨ι z.val, by
      apply (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ Q₀.l).mpr
      intro y
      have hz := (LieModule.mem_maxTrivSubmodule ℂ Q₀.l Q₀.l z.val).mp z.property y
      rw [← LieHom.map_lie, ← lie_skew z.val y, hz, neg_zero, map_zero]⟩
    have hz := congrArg (lift χ) (hE zU)
    change lift χ (inc E.toLieHom (ι z.val)) = lift χ (ι z.val) at hz
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at hz
    exact hz
  obtain ⟨⟨z, d⟩, rfl⟩ := Q₀.leviCenterDerivedEquiv.surjective x
  change χE (Q₀.leviCenterDerivedEquiv (z, d)) = χ (Q₀.leviCenterDerivedEquiv (z, d))
  rw [Q₀.leviCenterDerivedEquiv_apply, map_add, map_add, hc z,
    lieCharacter_apply_of_mem_derived χE d.property, lieCharacter_apply_of_mem_derived χ d.property]

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The native-to-mixed Cartan equivalence transports the outer nilradical
half-density. The associated Levi character is fixed on the centre and
annihilates the derived ideal. -/
theorem centralNativeFullCartanEquiv_rhoU (H : (Q).C.h) :
    (G).rhoU (centralNativeFullCartanEquiv s hs H) = (Q).rhoU H := by
  let E := centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform
  let F := centralNativeFullCartanEquiv s hs
  let j₀ := LieSubalgebra.inclusion (Q).cartan_le_levi
  let j₁ := LieSubalgebra.inclusion (G).cartan_le_levi
  have hH : E (j₀ H) = j₁ (F H) := DFunLike.congr_fun
    (centralOriginalFineLeviCartanChange_cartan hs hpos μ hμ hlen hform) H
  calc
    _ = (Q).leviRhoUCharacter (j₁ (F H)) := rfl
    _ = (Q).leviRhoUCharacter (E (j₀ H)) := congrArg (Q).leviRhoUCharacter hH.symm
    _ = (Q).leviRhoUCharacter (j₀ H) := leviCharacter_apply_of_envelopingCentreFixed (Q) E
      (centralOriginalFineLeviCartanChange_fixes_centre hs hpos μ hμ hlen hform) (Q).leviRhoUCharacter _
    _ = _ := (Q).leviRhoUCharacter_restrict H

end ClassicalFPP.SectionFour
