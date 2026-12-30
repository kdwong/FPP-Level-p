import AlgebraicFPP.StarDeterminantSupport
import AlgebraicFPP.StarDeterminantNegative
import AlgebraicFPP.StarDeterminantHermitian
import AlgebraicFPP.StarDeterminantSpectrum
import AlgebraicFPP.CompactSubquotientMultiplicity
import AlgebraicFPP.Symplectic.DominantParameter
import ClassicalFPP.SectionEightRealAxes
import ClassicalFPP.SectionEightDeterminantLowest

/-! An intrinsic residual sign criterion for a simple representation containing a determinant type. -/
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
  {t : ℤ} {μ : CompactType A} {X : HC.{0} R.pair}
local notation "Y" => inCoordinates R X

/-- Lemma 8.1 in terms of the given irreducible representation.
Occurrence of the determinant type suffices. The real infinitesimal
character can be specified on any positive Cartan. -/
theorem lemma81_of_occurrence (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {U : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : U.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    D.IsLowest (Y).coaction μ ∧ μ.OccursOnce (Y).coaction ∧
      (∃ H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X H ∧
        ∀ v : μ.isotypic (Y).coaction, v.val ≠ 0 → 0 < (H v v).re) ∧
      (Λ.OutsideFPP →
        ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ε*t ≤ 0 →
          ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
            ∀ H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X H →
              (∀ v : μ.isotypic (Y).coaction, v.val ≠ 0 → 0 < (H v v).re) →
              ∃ v : τ.isotypic (Y).coaction, (H v v).re < 0) := by
  obtain ⟨s,hr⟩ := C.exists_real_axes hd (C.chamber C.order) hD
  let C' := C.rescaled s
  let T := C'.chamber C'.order
  have hw' : D.IsHighestWeight μ (C'.weight (fun _ ↦ t)) := hw
  obtain ⟨x,hx,hn,he,S,hS,hs,hq,_⟩ :=
    star_determinant_support T hd K hK hP hr hδ ht hX ho hw' Λ hχ
  have hc : HasInfinitesimalCharacter X.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)) := he.symm ▸ hχ
  refine ⟨C.determinant_lowest hD hK ht hX ho hw,
    hs.of_subquotient K.linearlyReductive (L := Y) hq ho,
    star_determinant_hermitian T hd K hK hP hr hδ ht hx hn hX ho hw' hc,?_⟩
  intro hout ε hε hεt
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter T.ordinaryCartan Λ
  have hf := determinant_spectrum_of_character T hd hδ hn ν (he.trans hν.symm)
    ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)
  obtain ⟨τ,hτ,hN,hE⟩ := C.determinant_exterior hd K.algebraicPoints hK (by omega) ht hw hε hεt
  refine ⟨τ,hE,hN,?_⟩
  intro H hH hpos
  exact determinant_negative_of_spectrum T hd K hK hP hr hδ ht hx hn hX ho hw'
    hc hf H hH hpos hε hεt τ hτ hN

end ClassicalFPP.ABPTV
