import AlgebraicFPP.StarDeterminantNegative
import AlgebraicFPP.StarDeterminantSeries
import AlgebraicFPP.StarDeterminantHermitian
import ClassicalFPP.SectionEightRealAxes
import ClassicalFPP.SectionEightDeterminantAdmissible
import ClassicalFPP.SectionEightDeterminantLowest

/-! The residual determinant constituent, its lowest compact type and the signs in the original compact coordinates. -/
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
  (C : StarCoordinates D n) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {t : ℤ} {μ : CompactType A}

/-- On the original compact Cartan a determinant type gives a unique
simple constituent for every decreasing nonnegative row. Its normalized
invariant form is negative in each permitted direction when the
corresponding type D inequalities fail. The real split axes are constructed
once and for all rows. -/
theorem lemma81_residual_character (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t))) :
    ∃ (s : Fin n → ℂˣ)
      (hr : ∀ i, complexificationConjugation g ((C.rescaled s).splitAxis hd i) =
        (C.rescaled s).splitAxis hd i),
      ∀ x : Fin (r+1) → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
        ∃ S : Representations.{0} P.pairCoordinates,
          (C.rescaled s).IsDeterminantSeries hd K hP hr t x μ S ∧
          FiniteTypeMultiplicities S.coaction ∧ μ.OccursOnce S.coaction ∧
          ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧
            D.IsLowest (inCoordinates R J).coaction μ ∧ μ.OccursOnce (inCoordinates R J).coaction ∧
            (∀ M : HC.{0} R.pair, Simple M → M.obj.IsSubquotient S →
              μ.Occurs (inCoordinates R M).coaction → Nonempty (M ≅ J)) ∧
            ∃ H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ, HermitianOn R J H ∧
              (∀ u : μ.isotypic (inCoordinates R J).coaction, u.val ≠ 0 → 0 < (H u u).re) ∧
              (OutsideDeterminantSpectrum x δ t →
                ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ε*t ≤ 0 →
                  ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
                    ∃ v : τ.isotypic (inCoordinates R J).coaction, (H v v).re < 0) := by
  obtain ⟨s,hr⟩ := C.exists_real_axes hd (C.chamber C.order) hD
  let C' := C.rescaled s
  let T := C'.chamber C'.order
  have hw' : D.IsHighestWeight μ (C'.weight (fun _ ↦ t)) := hw
  refine ⟨s,hr,?_⟩
  intro x hx hn
  obtain ⟨S,hS,ho,J,hJ,hq,hμ,hμ',hχ,hunique⟩ :=
    star_determinant_constituent T hd K hK hP hr hδ ht hw' x
  obtain ⟨H,hH,hpos⟩ :=
    star_determinant_hermitian T hd K hK hP hr hδ ht hx hn hJ hμ hw' hχ
  refine ⟨S,hS,C'.determinant_series_admissible hd T hδ K hP hr hS,ho,J,hJ,hq,
    C.determinant_lowest hD hK ht hJ hμ hw,hμ',?_,H,hH,hpos,?_⟩
  · intro M hM hm hu
    exact hunique M hM hu (C'.determinant_subquotient_character hd T hδ hK K hP hr hS
      (J := M) hm)
  intro hout ε hs he
  obtain ⟨τ,hτ,hN,hE⟩ := C.determinant_exterior hd K.algebraicPoints hK
    (by omega) ht hw hs he
  exact ⟨τ,hE,hN,determinant_negative_of_spectrum T hd K hK hP hr hδ ht hx hn hJ hμ hw'
    hχ hout H hH hpos hs he τ hτ hN⟩

end ClassicalFPP.ABPTV
