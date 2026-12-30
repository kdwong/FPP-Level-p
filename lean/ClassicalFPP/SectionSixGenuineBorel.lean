import ClassicalFPP.SectionSixCoverPair
import ClassicalFPP.SectionSixSplitAssignment

/-! Genuine normalized coefficients on the determinant cover of the unitary Borel. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFour
universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "M" => UnitaryMatrixLie p q

open CategoryTheory DeterminantRoot ClassicalFPP.RationalComodule
attribute [local instance] DeterminantRoot.hopf

local notation "χ" => inducingDeterminant Q
local notation "π" => projection (inducingDeterminant Q)
local notation "z₀" => root (inducingDeterminant Q)

/-- The half-determinant twist is defined on the actual double cover
of the compact inducing group and has half-trace differential. -/
theorem genuineBorel_differential (Y : Q.borel) :
    (half (χ)).differential Y = (C.lie (Y : g)).trace / 2 :=
  inducingHalfDeterminant_differential Q (π) (z₀) (root_sq (χ)) Y

theorem genuineBorel_points (hD : AlgebraicPointsSeparate D) :
    AlgebraicPointsSeparate (DeterminantRoot.Ring (inducingDeterminant Q).value.val) :=
  separates _ (inducingDeterminant Q).value.isGroupLikeElem_val.isUnit hD

/-- Lemma 6.1 on the genuine lattice. The two normalized coefficients
are on the original Borel and its determinant double cover. The
nontrivial kernel element acts by minus the identity. The action on
each hyperbolic pair is the same on the two coefficients, with the
assigned exponent and the modular correction retained. -/
theorem lemma61_genuine_coefficient (hD : AlgebraicPointsSeparate D) (hd : d.IsValid) :
    ∃ W : Representations.{u} Q.borelPair, Q.HasInducingCharacter W ∧
      HasGenuineInducingCharacter Q (π) (z₀) (genuine (χ) W) ∧
      (∀ w : W.V, atPoint (minusPoint (χ)) (genuine (χ) W).coaction w = -w) ∧
      (∀ (k : Fin d.length) (r : Fin (min (d.block k).topSize (d.block k).bottomSize))
        (w : W.V), (genuine (χ) W).action (splitElement Q k r) w =
          W.action (splitElement Q k r) w ∧
          W.action (splitElement Q k r) w =
            ((2 : ℂ) * (((d.block k).exponent r + d.splitRho (upperSlot k r) : ℝ) : ℂ)) • w) ∧
      ∀ V : Representations.{u} (pair (χ)), HasGenuineInducingCharacter Q (π) (z₀) V →
        Nonempty (V ≅ genuine (χ) W) := by
  obtain ⟨W, hW⟩ := exists_unitary_full_inducing_coefficient Q hD hd
  have hg : HasGenuineInducingCharacter Q (π) (z₀) (genuine (χ) W) :=
    inducingHalfDeterminant_lift Q (π) (z₀) (root_sq (χ)) W hW
  refine ⟨W, hW, hg, genuine_kernel (χ) W, ?_, fun V hV ↦ ?_⟩
  · intro k r w
    have he := splitElement_action Q k r hW w
    exact ⟨(genuine_splitElement_action Q k r hg w).trans he.symm, he⟩
  · exact genuine_inducing_coefficient_descent Q (π) (z₀) (root_sq (χ))
      (genuineBorel_points Q hD) V hV W hW

end ClassicalFPP.SectionSix
