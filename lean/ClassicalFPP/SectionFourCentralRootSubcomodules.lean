import ClassicalFPP.SectionFourCentralRootEigenspace
import ClassicalFPP.SectionFourCentralHalfRootChoice
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise
import ClassicalFPP.RationalFixedAdjointEigenspace

/-! The actual root spaces and their selected sum carry the full common compact coaction. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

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
local notation "B" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The actual root space, with the rational coaction of the full common
compact stabilizer, including its disconnected components. -/
def centralOriginalRootSubcomodule (β : (G).cartan.root) :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let H := centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform
  exact RationalComodule.fixedAdjointEigenspace (P).adjoint
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    H.val (centralOriginalCommonAdjoint_fixes_cartan s hs μ hlen hform H)
    (β.1 H)

theorem centralOriginalRootSubcomodule_carrier (β : (G).cartan.root) :
    letI := (P).adjoint
    (centralOriginalRootSubcomodule s hs hpos μ hμ hlen hform β).toSubmodule =
      (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule := by
  letI := (P).adjoint
  exact (RationalComodule.fixedAdjointEigenspace_toSubmodule (P).adjoint
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform).val
    (centralOriginalCommonAdjoint_fixes_cartan s hs μ hlen hform
      (centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform))
    (β.1 (centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform))).trans
      (centralOriginalSeparatingCartan_rootSpace s hs hpos μ hμ hlen hform β).symm

/-- The sum of precisely the selected nonimaginary root spaces carries the
same full compact rational coaction. -/
def centralOriginalHalfRootSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  exact ⨆ β : (G).cartan.root,
    ⨆ (_ : β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform),
      centralOriginalRootSubcomodule s hs hpos μ hμ hlen hform β

theorem centralOriginalHalfRootSubcomodule_carrier :
    letI := (P).adjoint
    (centralOriginalHalfRootSubcomodule s hs hpos μ hμ hlen hform).toSubmodule =
      ⨆ β : (G).cartan.root,
        ⨆ (_ : β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform),
          (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule := by
  letI := (P).adjoint
  simp only [centralOriginalHalfRootSubcomodule,
    TauCeti.Subcomodule.iSup_toSubmodule]
  apply iSup_congr
  intro β
  apply iSup_congr
  intro hβ
  exact centralOriginalRootSubcomodule_carrier s hs hpos μ hμ hlen hform β

end ClassicalFPP.SectionFour
