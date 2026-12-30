import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourLemma47AssociatedParabolics

/-! The infinitesimal action under the identification of two inducing fibres. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (d c : Fin n → ℝ)

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "L'" => lemma47OriginalSplitLeviLie n c
local notation "Q" => lemma47SplitLeviPair d
local notation "Q'" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction d
local notation "r'" => lemma47SplitCompactComplexRestriction c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (h : ∀ i j : Fin n ⊕ Fin n, w d i = w d j ↔ w c i = w c j)
variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c))
  (hf : f.comp (lemma47SplitCompactComplexRestriction d) = lemma47SplitCompactComplexRestriction c)

local notation "J" => lemma47AssociatedLeviLieMap d c h

set_option maxHeartbeats 795000 in
theorem lemma47AssociatedLevi_fibreAction (X : Representations.{0} Q)
    (Y : L') (z : X.V) :
    (lemma47AssociatedLeviFibre d c h f hf X).symm (X.action ((J) Y) z) =
      ((lemma47AssociatedLeviTransport d c h f hf).obj X).action Y
        ((lemma47AssociatedLeviFibre d c h f hf X).symm z) := rfl

end ClassicalFPP.SectionFour
