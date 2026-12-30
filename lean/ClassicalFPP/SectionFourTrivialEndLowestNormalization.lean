import ClassicalFPP.SectionFourTrivialPrescribedEndEvaluations
import ClassicalFPP.SectionFourTrivialEndNativeTypes
import ClassicalFPP.SectionFourTrivialEndReflectionFrame

noncomputable section

set_option quotPrecheck false

open CategoryTheory Matrix Representation WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "grade" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ) (q : Fin b)

local notation "y" => s.descendingWall i
local notation "Jend" => (Sum.inr (Sum.inr q) : J)
local notation "P₀" => lemma47SplitLeviPair x
local notation "C₁" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)
local notation "ea" => prescribedEndActiveEquiv e q
local notation "L" => ComplementaryRootSignature.endBlockMap Jend
local notation "lab" => (L ∘ lemma47ProductBlockLabel (n := n) e)
local notation "axes" => blockAxesOfEquiv lab none (ea).symm
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
local notation "ρ" c => pointRepresentation c
local notation:max "θ" A:arg side:arg => ρ (endNativeCompactType A side)


/-- The normalization of the relative end operator on the lowest
active compact multiplicity. It is stated on the inducing evaluations
and concerns only the algebraic relative standard modules. -/
def PrescribedEndLowestNormalization
    (Z : Representations P₀) (A : ℕ) (T : V Z false ⟶ V Z true) : Prop :=
  ∀ (c : (B y) →ₐc[ℂ] C₁)
    (_ : c.comp (lemma47SplitCompactComplexRestriction y) = lemma47NativeBlockCoordinate axes)
    (l : (θ A false).IntertwiningMap ((ρ (V Z false).coaction).comp (BialgHom.mapDomain c))),
      ∀ u, ev Z true (Representations.linearMap T (l u)) = ev Z false (l u)

end ClassicalFPP.SectionFour
