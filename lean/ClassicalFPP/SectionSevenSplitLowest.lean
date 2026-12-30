import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenSplitNormComparison
import ClassicalFPP.SectionSevenEvenSignature
import ClassicalFPP.SectionSevenSpinTorus
import ClassicalFPP.SectionSixOriginalInvariantGram
import ClassicalFPP.SectionSixOriginalCompactSites

/-! The minimal compact types of the split group in dimension
four, for every admissible invariant form on the weights. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionSeven

theorem SpinTorus.real_coefficients {I A₀ g₀ : Type} [Fintype I] [DecidableEq I] [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
    {D : CompactWeightData P} {B : Basis I ℂ D.h}
    {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (R : SpinTorus D B) (hg : R.Genuine X)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    ∀ i, (B.dualBasis.repr χ i).im = 0 := by
  obtain ⟨m,_,he⟩ := R.half_integral hg ho hχ
  intro i
  rw [Basis.dualBasis_repr,he]
  norm_num

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin 1) (Fin 0) (Fin 1))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin 1) (Fin 0) (Fin 1))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin 1) (Fin 0) (Fin 1))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin 1) (Fin 0) (Fin 1))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin 1) (Fin 0) (Fin 1) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin 0) (Fin 1) (Fin 0) (Fin 1) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin 0) (Fin 1) (Fin 0) (Fin 1) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin 1) (Fin 0) (Fin 1) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin 0) (Fin 0) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin 1) (Fin 0) (Fin 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin 1) (Fin 0) (Fin 1)
local notation "color" => orthogonalRowColor (Fin 0) (Fin 1) (Fin 0) (Fin 1)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin 1) (Fin 0) (Fin 1))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

include C in
theorem split_spin_lowest (hpos : D.positiveElement = T₀)
    (R : SpinTorus D (Basis.ofEquivFun (coords))) (hg : R.Genuine X)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2) : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ := by
  have hr : D.rho = 0 := by
    rw [signature_original_compact_rho P D hθ hD hpos (by decide) (by decide)]
    norm_num [Fin.sum_univ_one]
  refine ⟨ho,χ,hχ,fun ν ψ ho' hψ ↦ ?_⟩
  simp only [CompactWeightData.cost,hr,smul_zero,add_zero]
  refine split_weight_cost_le (e₀) D.weightForm D.symmetric D.positive
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD (by decide) (by decide) _ _)
    (R.real_coefficients hg ho hχ) (R.real_coefficients hg ho' hψ) hs ?_
  intro s h
  let t : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ s)
  let T := (coords).symm t
  have he (i) : e₀ i T = t i := by
    rw [chosen_basis_eq P hθ D hD]
    exact congrFun ((coords).apply_symm_apply t) i
  refine ⟨T,he _,he _,even_signature_coset P hθ D hD C hX ho ho' hχ hψ T ?_⟩
  intro i
  rw [he]
  rcases i with i | j
  · exact Or.inl rfl
  change (s : ℂ) = 1 ∨ (s : ℂ) = -1
  rcases h with rfl | rfl <;> norm_num

end ClassicalFPP.SectionSeven
