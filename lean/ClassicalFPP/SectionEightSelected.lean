import ClassicalFPP.SectionEightCut
import ClassicalFPP.SectionEightSeparation
import ClassicalFPP.SectionSixCutInduction

/-! Spectral separation for the actual shifted inducing parameter of Section 8. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
open SectionThree SectionSix.IntegralDatum
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q)
  {ω : Module.Dual ℂ Q.C.h}

local notation "e" => C.foldedBasis T
local notation "v" => fun i : Fin n ↦ ((e).repr ω i).re

/-- The parameter may be any representative of the infinitesimal character.
A violation gives a separated interval or a nonempty set of moving planes. -/
theorem character_alternatives {r d : ℕ} {t : ℝ} {x : Fin r → ℝ} {c : Fin n → ℝ}
    (R : ResidualCoordinates c (v) x d t)
    (un : ∀ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |(v) i|) ℓ h →
      (∀ j, |(v) (R.incl j)| ≤ ℓ) → PositiveBounds c (v) ℓ h)
    (steps : (∀ i, 0 < c i) → r = 0 → UnitSteps (v))
    (Λ : Q.C.DominantRealParameter) (hc : Q.C.centralCharacter ω = Q.C.centralCharacter Λ.val.val)
    (hout : Λ.OutsideFPP) :
    Separated c (v) ∨ ∃ S, Moving x d t S := by
  have he := C.folded_root_range T
  obtain ⟨α,pos,hα⟩ := character_simpleViolation Q.C Λ ω hc hout
  have hm : Q.C.rootSystem.root α ∈ compactRowCoordinateRoots (Fin 0) (e) :=
    he ▸ Set.mem_range_self α
  let _ : Nonempty (Fin n) := hm.2.elim (fun h ↦ ⟨h.2.choose⟩) (fun h ↦ ⟨h.choose⟩)
  have out : Violation 0 (v) := hα.orthogonal (d := 0) (e) he
  exact R.alternatives out un steps

end StarCoordinates
end ClassicalFPP.SectionEight
