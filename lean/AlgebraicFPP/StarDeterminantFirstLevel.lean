import AlgebraicFPP.StarLemma81Occurrence
import AlgebraicFPP.SimpleLowestSign

/-! First-level detection without a support assumption in the determinant case. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  (C : StarCoordinates D n)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {t : ℤ} {μ : CompactType A} {X : HC.{0} R.pair}
local notation "Y" => inCoordinates R X

/-- The first-level conclusion for a given irreducible Hermitian
representation containing a determinant type. No hypothesis on a
proper weakly good realization is needed in this case. -/
theorem star_determinant_firstLevel (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (ht : -1 ≤ t ∧ t ≤ 1)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {U : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : U.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hout : Λ.OutsideFPP) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (hH : HermitianOn R X H) :
    IndefiniteOn H (firstLevel R D X) := by
  have hn : 1 < n := by
    simpa only [Fintype.card_fin] using Fintype.one_lt_card_iff_nontrivial.mpr
      (inferInstance : Nontrivial (Fin n))
  let r := n / 2 - 1
  let δ := n % 2
  have hd : n = 2 * (r + 1) + δ := by unfold r δ; omega
  have hδ : δ ≤ 1 := by unfold δ; omega
  obtain ⟨hl,hm,_,hs⟩ := lemma81_of_occurrence C hd K hK hP hD hδ ht hX ho hw Λ hχ
  obtain ⟨ε,hε,hεt⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε*t ≤ 0 := by
    by_cases h : t ≤ 0
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; omega⟩
  obtain ⟨τ,_,hN,hn⟩ := hs hout ε hε hεt
  exact indefinite_of_simple_lowest_negative K hP hl hm hN hn H hH

end ClassicalFPP.ABPTV
