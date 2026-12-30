import AlgebraicFPP.Symplectic.RelativeSplitData
import AlgebraicFPP.Symplectic.SplitTraceCoordinates
import AlgebraicFPP.Symplectic.DiscretePositiveForm
import ClassicalFPP.SectionFourTrivialRelativeWallRadical

/-! Conjugate infinitesimal actions on the inducing coefficient. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates C h} [Q.Presentation]

variable {d c : Fin n → ℝ} {M : NormalizedData (lemma47SplitLeviPair c) Q}
    {χ : PairCharacter M.parabolicData.parabolicPair} {Z : Representations.{0} Q}
    (hP : EnvelopingCoaction.PreservesBracket (lemma47SplitLeviPair c).adjoint)

local notation "q" => M.parabolicData.parabolic
local notation "π₀" => M.parabolicData.projection
local notation "Γ" => splitLeviPairConjugation c
local notation "F" => symplecticComplexification (I := Fin n)

/-- Block projection commutes with conjugation, since it only discards
the entries between different blocks. -/
theorem splitLeviProjection_conjugate (d : Fin n → ℝ) (U V : p d)
    (hUV : complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) U.val = V.val) :
    (splitLeviPairConjugation d).lie (lemma47OriginalSplitLeviProjection n d U) =
      lemma47OriginalSplitLeviProjection n d V := by
  apply Subtype.ext
  rw [splitLeviPairConjugation_lie]
  apply (F).injective
  apply Subtype.ext
  ext i j
  change (F (complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)
      (lemma47OriginalSplitLeviProjection n d U).val)).val i j =
    (F (lemma47OriginalSplitLeviProjection n d V).val).val i j
  rw [symplecticComplexification_conjugation n, Matrix.map_apply,
    lemma47OriginalSplitLeviProjection_entry, lemma47OriginalSplitLeviProjection_entry,
    ← hUV, symplecticComplexification_conjugation n, Matrix.map_apply]
  split <;> simp

/-- For a refinement of flags the entire finer Levi belongs to the
coarser one, hence the relative projection is onto. -/
theorem RelativeSplitInduction.surjective_unimodular (hR : RelativeSplitInduction d c M χ Z) :
    Function.Surjective (π₀) ∧ ∀ U, LinearMap.trace ℂ h (LieAlgebra.ad ℂ h U) = 0 := by
  obtain ⟨j, hZ, hj⟩ := hR.discrete
  obtain ⟨hs, ht⟩ := hZ.surjective_unimodular
  refine ⟨?_, ht⟩
  intro Y
  obtain ⟨X, rfl⟩ := hs Y
  let V : l c := ⟨X.val, lemma47SplitLevi_le_of_refinement d c hR.refines X.property⟩
  have hV : V ∈ q := by
    rw [hR.parabolic]
    exact lemma47OriginalSplitLevi_le_parabolic n d X.property
  let U := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n d) X
  exact ⟨⟨V, hV⟩, (hj ⟨V, hV⟩ U rfl).trans (congrArg j (lemma47OriginalSplitLeviProjection_retraction n d X))⟩

/-- The positive form of the discrete fibre pairs the infinitesimal
actions of two conjugate elements of the relative parabolic. -/
theorem RelativeSplitInduction.positive_skew (hR : RelativeSplitInduction d c M χ Z) :
    ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ (U V : q), (Γ).lie U.val = V.val → ∀ x y,
        b (Z.action (π₀ V) x) y + b x (Z.action (π₀ U) y) = 0 := by
  obtain ⟨j, hZ, hj⟩ := hR.discrete
  obtain ⟨b, hs, hp, ha⟩ := hZ.positive.complex_skew
  refine ⟨b, hs, hp, ?_⟩
  have hmem (U : q) : U.val.val ∈ p d := by
    exact (le_of_eq hR.parabolic : (q) ≤ (p d).comap (l c).incl) U.property
  let i (U : q) : p d := ⟨U.val.val, hmem U⟩
  intro U V he x y
  have hUV := splitLeviProjection_conjugate d (i U) (i V)
    (congrArg (fun W : l c ↦ W.val) he)
  rw [hj V (i V) rfl, hj U (i U) rfl, ← hUV]
  exact ha _ x y

end ClassicalFPP.SectionFour
