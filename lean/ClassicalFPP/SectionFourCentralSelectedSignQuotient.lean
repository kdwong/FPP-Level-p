import ClassicalFPP.SectionFourSelectedZeroFactor
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourCentralZeroFibreLineWeight

/-! The prescribed zero-content factor has exactly the sign lines
required in the central normal form. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (hc : signedContent mu ≠ 0)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : X.IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest X.compactAction delta)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ))))
    (h23 : Theorem23Statement (originalSymplecticCartanPair n))

local notation "c" => signedContent mu
local notation "r" => (contentLevelIndexSet c 0).card
local notation "C" => originalContentBottomLayerCartan n mu hmu hc
local notation "L" => originalContentBottomLayerInput n mu hmu hc X delta hX hlow hweight
local notation "c₀" => c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr

/-- The actual selected residual representation, already used in
Proposition 4.3, is a Langlands quotient with exactly j sign coordinates
and b trivial coordinates. The residual representation is unchanged. -/
include hlen hform in
theorem centralSelectedZero_sign_quotient
    (S : OriginalContentSelectedZeroFactors n mu hmu hc (C) X (L) h23)
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement) :
    r = j + b ∧
      ∃ (T : Set.powersetCard (Fin r) j) (nu : Module.Dual ℂ (Fin r → ℂ)),
        OrdinaryInduction.ZeroFinePrincipalData.IsDominant nu ∧
        OrdinaryInduction.ComparisonData.IsPrescribedQuotient
          (zeroGradeHarishChandraAction (c₀) (zeroContentProductAxes_zero_grading c)
            S.W S.W_harishChandra).toGKModule
          ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule T.val) nu) := by
  let Y := zeroGradeHarishChandraAction (c₀) (zeroContentProductAxes_zero_grading c)
    S.W S.W_harishChandra
  obtain ⟨delta₀, hdelta₀, hw₀⟩ := originalContentSelectedZero_prescribed_lowest
    n mu hmu hc (C) X (L) h23 rfl S
  have hY := zeroGradeHarishChandraAction_irreducible (c₀) (zeroContentProductAxes_zero_grading c)
    S.W S.W_harishChandra S.W_irreducible
  obtain ⟨hk, hrow⟩ := central_normal_zero_fibre_canonical_line_weight mu hlen hform
  obtain ⟨gamma, hgamma, hdim, hocc, nu, hdom, ⟨q, hq⟩, _⟩ :=
    hSRV S.W.V Y (zeroContentFibreWeight mu) (zeroContentFibreWeight_antitone mu hmu)
      delta₀ hY hdelta₀ hw₀ (zeroContentFibreWeight_compactParameter mu hmu)
  have hwline : (originalNativeCompactWeightData r).IsHighestWeight delta₀
      (originalNativeCompactWeight r
        (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))) := by
    simpa only [hrow, centralLineWeight] using hw₀
  obtain ⟨T, ⟨e⟩⟩ := centralZero_fine_occurrence_sign_subset hk delta₀ hwline
    gamma hgamma hdim hocc
  let N := originalZeroFinePrincipalData r
  let eI : N.principal (centralSubsetSignModule T.val) nu ≅ N.principal gamma nu :=
    (N.induction.parameterFunctor (N.split.character nu)
      (originalSymplecticCartanPair r).preservesBracket).mapIso e
  have heI : Function.Surjective (GKModule.linearMap eI.hom) := by
    intro v
    refine ⟨GKModule.linearMap eI.inv v, ?_⟩
    exact LinearMap.congr_fun (congrArg GKModule.linearMap eI.inv_hom_id) v
  exact ⟨(central_normal_zero_fibre_counts mu hlen hform).2.2,
    T, nu, hdom, hY, eI.hom ≫ q, hq.comp heI⟩

end ClassicalFPP.SectionFour
