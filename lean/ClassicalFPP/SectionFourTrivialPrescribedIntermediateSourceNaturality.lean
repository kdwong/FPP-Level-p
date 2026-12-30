import ClassicalFPP.SectionFourTrivialCompactRestrictionNaturality
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateAmbient
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateLocalShift

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour


section Restriction

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (X X' : Representations.{0} P) (Y Y' : Representations.{0} Q)
    (i : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ))
    (R : IntertwiningMap ((pointRepresentation X.coaction).comp i) (pointRepresentation Y.coaction))
    (R' : IntertwiningMap ((pointRepresentation X'.coaction).comp i) (pointRepresentation Y'.coaction))
    (a : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction))
    (b : (pointRepresentation Y.coaction).Equiv (pointRepresentation Y'.coaction))

private def RestrictionCommutes : Prop := ∀ u : X.V, R' (a u) = b (R u)

private theorem restrictionCommutes_of_evaluation
    {D : Type} [AddCommGroup D] [Module ℂ D]
    (ε : X.V →ₗ[ℂ] D) (ε' : X'.V →ₗ[ℂ] D) (η : Y.V →ₗ[ℂ] D) (η' : Y'.V →ₗ[ℂ] D)
    (hR : ∀ u, η (R u) = ε u) (hR' : ∀ u, η' (R' u) = ε' u)
    (ha : ∀ u, ε' (a u) = ε u) (hb : ∀ u, η' (b u) = η u)
    (hsep : ∀ u, (∀ k : WithConv (B →ₐ[ℂ] ℂ), η' (atPoint k.ofConv Y'.coaction u) = 0) → u = 0) :
    RestrictionCommutes X X' Y Y' i R R' a b :=
  compactRestriction_commutes_of_evaluation i
    (pointRepresentation X.coaction) (pointRepresentation X'.coaction)
    (pointRepresentation Y.coaction) (pointRepresentation Y'.coaction)
    R R' a b ε ε' η η' hR hR' ha hb hsep

end Restriction

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedIntermediateLocalStandard
  prescribedIntermediateRestriction prescribedIntermediateAmbientShift prescribedIntermediateLocalShift
  prescribedIntermediateAmbientEvaluation prescribedIntermediateLocalEvaluation prescribedFineCoefficient

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

section Constancy

local notation:max "T₀" a:arg t:arg v:arg => prescribedIntermediateLocalStandard (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he S s href Z a t v
local notation:max "S₀" a:arg t:arg v:arg =>
  prescribedComplementaryStandardModule (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he S s href Z t v (prescribedIntermediateSide e d S a)
local notation:max "R₀" a:arg t:arg v:arg => prescribedIntermediateRestriction (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he S s href Z a t v
local notation:max "F₀" a:arg t:arg v:arg => prescribedIntermediateLocalShift (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he S s href Z a t v
local notation:max "E₀" a:arg t:arg v:arg => prescribedIntermediateAmbientShift (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he S s href Z a t v
local notation:max "evA" a:arg t:arg v:arg =>
  prescribedIntermediateAmbientEvaluation e d hd he S s href Z a t v
local notation:max "evL" a:arg t:arg v:arg =>
  prescribedIntermediateLocalEvaluation e d hd he S s href Z a t v

set_option maxHeartbeats 1000000 in
/-- Restriction to the moving Levi commutes with the compact
identifications induced by the common determinant twist. -/
theorem prescribedIntermediateShift_restriction (side : Bool) (t : J → ℂ) (z : ℂ) :
    RestrictionCommutes (S₀ side t 0) (S₀ side t z) (T₀ side t 0) (T₀ side t z)
      (BialgHom.mapDomain (r c)) (R₀ side t 0) (R₀ side t z) (E₀ side t z) (F₀ side t z) :=
  restrictionCommutes_of_evaluation (S₀ side t 0) (S₀ side t z) (T₀ side t 0) (T₀ side t z)
    (BialgHom.mapDomain (r c)) (R₀ side t 0) (R₀ side t z) (E₀ side t z) (F₀ side t z)
    (evA side t 0) (evA side t z) (evL side t 0) (evL side t z)
    (prescribedIntermediateRestriction_evaluation e d hd he S s href Z side t 0)
    (prescribedIntermediateRestriction_evaluation e d hd he S s href Z side t z)
    (prescribedIntermediateAmbientShift_evaluation e d hd he S s href Z side t z)
    (prescribedIntermediateLocalShift_evaluation e d hd he S s href Z side t z)
    (prescribedIntermediateLocalEvaluation_separates e d hd he S s href Z side t z)

theorem prescribedIntermediateSourceShift_restriction (t : J → ℂ) (z : ℂ) :
    RestrictionCommutes (S₀ false t 0) (S₀ false t z) (T₀ false t 0) (T₀ false t z)
      (BialgHom.mapDomain (r c)) (R₀ false t 0) (R₀ false t z) (E₀ false t z) (F₀ false t z) :=
  prescribedIntermediateShift_restriction e d hd he S s href Z false t z

end Constancy

end ClassicalFPP.SectionFour
