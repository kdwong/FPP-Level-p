import AlgebraicFPP.StarDeterminantSupport
import AlgebraicFPP.Symplectic.DominantParameter
import ClassicalFPP.SectionEightOrdinaryExponentUniqueness
import ClassicalFPP.SectionEightDeterminantCriterion

/-! The unique ordered support of a determinant constituent, and the
exact fundamental parallelepiped criterion in any positive Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {t : ℤ} [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- For a fixed determinant type there is exactly one ordered
nonnegative list with the prescribed infinitesimal character. The
given simple module occurs in the ordinary series for this list. -/
theorem star_determinant_unique_support (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {U : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : U.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ x : Fin (r+1) → ℝ, Antitone x ∧ (∀ i, 0 ≤ x i) ∧
      (∀ y : Fin (r+1) → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
        (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) y) =
          Λ.centralCharacter ↔ y = x)) ∧
      (Λ.InFPP ↔ Exponents.Bounds x δ ((t:ℝ)/2)) ∧
      ∃ S : Representations.{0} P.pairCoordinates,
        C.IsDeterminantSeries hd K hP hr t x μ S ∧ μ.OccursOnce S.coaction ∧
        X.obj.IsSubquotient S ∧
        ∀ M : HC.{0} R.pair, Simple M → M.obj.IsSubquotient S →
          μ.Occurs (inCoordinates R M).coaction → Nonempty (M ≅ X) := by
  obtain ⟨x,hx,hn,he,hS⟩ :=
    star_determinant_support T hd K hK hP hr hδ ht hX ho hw Λ hχ
  refine ⟨x,hx,hn,?_,?_,hS⟩
  · intro y hy hm
    constructor
    · intro h
      exact T.ordinary_exponents_injective hd hδ t hy hm hx hn (h.trans he.symm)
    rintro rfl
    exact he
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter T.ordinaryCartan Λ
  have hout := PositiveCartan.outside_iff_of_same_character hν
  rw [ν.outsideFPP_iff,Λ.outsideFPP_iff] at hout
  have hin : Λ.InFPP ↔ ν.InFPP := by simpa only [not_not] using not_congr hout.symm
  exact hin.trans (T.inFPP_iff_exponent_bounds hd hδ ht hx hn ν (he.trans hν.symm))

end ClassicalFPP.ABPTV
