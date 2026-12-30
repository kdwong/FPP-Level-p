import AlgebraicFPP.BothInductionExact
import SharedGK.Comparison.CanonicalLeft
import SharedGK.Comparison.CanonicalRight

/-! Exactness on short exact sequences in the algebraic Harish-Chandra category. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

open CategoryTheory.Limits LieAlgebra Langlands.HarishChandra

set_option autoImplicit false
set_option quotPrecheck false

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "Eₐ" => ambientBlocks ha P
local notation "Eₗ" => leviBlocks Q hb


set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem zeroMorphisms_of_comparison {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {F G : C ⥤ D}
    (e : F ≅ G) (h : F.PreservesZeroMorphisms) : G.PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso e

private theorem shortExact_of_comparison {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] {F G : C ⥤ D} [G.PreservesZeroMorphisms]
    (Y : ShortComplex C) (e : F ≅ G) (h : F.PreservesZeroMorphisms)
    (hY : (Y.map F).ShortExact) : (Y.map G).ShortExact :=
  ShortComplex.shortExact_of_iso (Y.mapNatIso e) hY

local notation "presL" => Q.leftCohomologicalInductionFunctor_preservesZeroMorphisms
  (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite
local notation "presR" => Q.rightCohomologicalInductionFunctor_preservesZeroMorphisms

instance leftInduction_preservesZeroMorphisms (n : ℕ) :
    (leftInduction Q ha hb n).PreservesZeroMorphisms := by
  let := ambientPresentation P ha
  let := restrictedPresentation Q hb
  let := (Eₐ).decidable
  let := (Eₗ).decidable
  exact zeroMorphisms_of_comparison (leftInductionIdentity Q ha hb n) (presL n)

instance rightInduction_preservesZeroMorphisms (n : ℕ) :
    (rightInduction Q ha hb n).PreservesZeroMorphisms := by
  let := ambientPresentation P ha
  let := restrictedPresentation Q hb
  exact zeroMorphisms_of_comparison (rightInductionIdentity Q ha hb n) (presR n)

/-- If the middle coefficient is admissible and has a weakly good
infinitesimal character, the original two normalized functors on algebraic
Harish-Chandra pairs preserve the given short exact sequence in degree S. -/
theorem weaklyGood_induction_shortExact (hreal : P.AdjointDefinedOverReal)
    (Y : ShortComplex (GK.{0} (levi Q hb))) (hY : Y.ShortExact)
    (hfin : (levi Q hb).group.FiniteMultiplicities Y.X₂.compactAction)
    (ξ : Module.Dual ℂ Q.C.h)
    (hχ : letI := restrictedPresentation Q hb
          Q.HasLeviInfinitesimalCharacter Y.X₂ ξ)
    (hw : ∀ β, 0 ≤ Q.shiftedPairing ξ β) :
    (Y.map (leftInduction Q ha hb Q.degree)).ShortExact ∧
      (Y.map (rightInduction Q ha hb Q.degree)).ShortExact := by
  let := ambientPresentation P ha
  let := restrictedPresentation Q hb
  let := (Eₐ).decidable
  let := (Eₗ).decidable
  let hC := (ambientPresentation P ha).separates
  let hB := (restrictedPresentation Q hb).separates
  let Z : Representations.{0} Q.leviPair := Y.X₂
  have hf : FiniteTypeMultiplicities Z.coaction := by
    apply (Q.leviPresentation.multiplicities_iff Z.coaction).mp
    rw [Z.action_coaction]
    exact hfin
  obtain ⟨hl, hr⟩ := Q.normalized_induction_middle_shortExact
    (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite
    hC hB (Eₐ).trivial (Eₐ).trivial_eq (Eₗ).trivial (Eₗ).trivial_eq
    hreal Y hY hf ξ hw hχ
  exact ⟨shortExact_of_comparison Y (leftInductionIdentity Q ha hb Q.degree) (presL Q.degree) hl,
    shortExact_of_comparison Y (rightInductionIdentity Q ha hb Q.degree) (presR Q.degree) hr⟩

end ClassicalFPP.ABPTV
