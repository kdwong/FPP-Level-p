import ClassicalFPP.SectionFourCentralCompactAveragePair
import ClassicalFPP.SectionFourCentralRootSubcomodules
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry
import ClassicalFPP.PairSubquotients

/-! The actual selected root spaces as a module for the full common Cartan pair. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "B" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The adjoint module of the full common compact stabilizer, pulled back
along the compact-average Lie map of the actual common Cartan. -/
abbrev centralOriginalCompactAverageAdjointModule : PairModule (C) :=
  PairModule.inflate
    (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform)
    (centralOriginalCompactAverageLie_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalCompactAverageLie_coaction s hs hpos μ hμ hlen hform)
    (centralOriginalCommonAdjointModule s hs μ)

/-- The selected sum of actual root spaces is stable under the Cartan
action by the compact-average map, as well as under the full compact
rational coaction. -/
def centralOriginalHalfRootStableSubmodule :
    (centralOriginalCompactAverageAdjointModule s hs hpos μ hμ hlen hform).StableSubmodule := by
  letI := (P).adjoint
  let L : LieSubmodule ℂ (G).cartan g :=
    ⨆ β : (G).cartan.root,
      ⨆ (_ : β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform),
        rootSpace (G).cartan (β.1 : (G).cartan → ℂ)
  have hL :
      (centralOriginalHalfRootSubcomodule s hs hpos μ hμ hlen hform).toSubmodule =
        L.toSubmodule := by
    rw [centralOriginalHalfRootSubcomodule_carrier]
    simp only [L, LieSubmodule.iSup_toSubmodule]
  refine ⟨centralOriginalHalfRootSubcomodule s hs hpos μ hμ hlen hform, ?_⟩
  intro H v hv
  let x : g := v
  have hvL : x ∈ L.toSubmodule := by
    rw [← hL]
    exact hv
  change (LieAlgebra.ad ℂ g (centralOriginalCompactAverageLie
    s hs hpos μ hμ hlen hform H)) x ∈
      (centralOriginalHalfRootSubcomodule s hs hpos μ hμ hlen hform).toSubmodule
  rw [hL]
  change ⁅(centralOriginalCompactAverageCartanLinear
      s hs hpos μ hμ hlen hform H : (G).cartan).val, x⁆ ∈ L
  exact L.lie_mem hvL

/-- The selected root-space sum with its actual Cartan pair action. -/
abbrev centralOriginalHalfRootPairModule : PairModule (C) :=
  (centralOriginalHalfRootStableSubmodule s hs hpos μ hμ hlen hform).asPairModule

instance centralOriginalHalfRootPairModule_finite :
    FiniteDimensional ℂ
      (centralOriginalHalfRootPairModule s hs hpos μ hμ hlen hform).V := by
  let X := centralOriginalCompactAverageAdjointModule s hs hpos μ hμ hlen hform
  let S := centralOriginalHalfRootStableSubmodule s hs hpos μ hμ hlen hform
  haveI : FiniteDimensional ℂ X.V := by
    change FiniteDimensional ℂ g
    infer_instance
  exact FiniteDimensional.of_injective S.inclusion Subtype.val_injective

end ClassicalFPP.SectionFour
