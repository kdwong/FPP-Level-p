import AlgebraicFPP.StarDeterminantNegative
import AlgebraicFPP.StarDeterminantSeries
import AlgebraicFPP.StarDeterminantHermitian
import ClassicalFPP.SectionEightDeterminantAdmissible
import ClassicalFPP.SectionEightDeterminantLowest
import ClassicalFPP.SectionEightSplitMatrixAxes
import ClassicalFPP.SectionEightPolarizedWeightData
import ClassicalFPP.SectionEightDeterminantKernelAction
import ClassicalFPP.SectionEightDeterminantKernelCriterion

/-! The full residual statement from the real orthogonal matrices and the compact covering map. -/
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
  {n : ℕ} [Nontrivial (Fin n)] {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
open WithConv

/-- Lemma 8.1 for matrix coordinates and a connected cover. The
kernel specifies exactly which determinant lines occur. For every row,
the principal series is admissible and the unique constituent containing
the line is identified by its infinitesimal character. On a double cover
the two half-determinant constituents are genuine. -/
theorem lemma81_matrix (K : CompactRealization A)
    (M : RealMatrixCoordinates P n) (p : DefiningProjection P M.phi)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hδ : δ ≤ 1) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧
      ∃ hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i,
        ∀ (t : ℤ) (_ : -1 ≤ t ∧ t ≤ 1),
          (t = 0 ∨ ∃ k, pointRepresentation p.action k = 1 ∧ k ≠ 1) ↔
          ∃ μ : CompactType A, D.IsHighestWeight μ (C.weight (fun _ ↦ t)) ∧
            ∀ x : Fin (r+1) → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
              let T := C.chamber C.order
              let χ := T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)
              ∃ S : Representations.{0} P.pairCoordinates,
                C.IsDeterminantSeries hd K hP hr t x μ S ∧
                FiniteTypeMultiplicities S.coaction ∧ μ.OccursOnce S.coaction ∧
                ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧
                  HasInfinitesimalCharacter J.obj.lieAction χ ∧
                  D.IsLowest (inCoordinates R J).coaction μ ∧ μ.OccursOnce (inCoordinates R J).coaction ∧
                  (∀ X : HC.{0} R.pair, Simple X → μ.Occurs (inCoordinates R X).coaction →
                    HasInfinitesimalCharacter X.obj.lieAction χ → Nonempty (X ≅ J)) ∧
                  (∀ k, pointRepresentation p.action k = 1 → k ≠ 1 → ∀ v : J.obj.V,
                    atPoint k.ofConv (inCoordinates R J).coaction v =
                      (if t % 2 = 0 then (1:ℂ) else -1) • v) ∧
                  ∃ H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ, HermitianOn R J H ∧
                    (∀ u : μ.isotypic (inCoordinates R J).coaction, u.val ≠ 0 → 0 < (H u u).re) ∧
                    (OutsideDeterminantSpectrum x δ t →
                      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ε*t ≤ 0 →
                        ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
                          ∃ v : τ.isotypic (inCoordinates R J).coaction, (H v v).re < 0) := by
  have hn : 2 ≤ n := by omega
  obtain ⟨D,C,hD,hφ⟩ := M.polarized.weight_data K.algebraicPoints hK
  change C.phi = M.phi at hφ
  let p' : DefiningProjection P C.phi :=
    ⟨p.action,by simpa only [hφ] using p.differential,p.kernel⟩
  have hr := C.splitAxis_real_matrix hd M hφ
  refine ⟨D,C,hD,hφ,hr,?_⟩
  intro t ht
  have htype := C.determinant_type_iff_kernel p' K.algebraicPoints hK hD hn K.linearlyReductive ht
  constructor
  · intro hadm
    obtain ⟨μ,hw⟩ := htype.mpr hadm
    refine ⟨μ,hw,?_⟩
    intro x hx hx₀
    let T := C.chamber C.order
    obtain ⟨S,hS,ho,J,hJ,hq,hμ,hμ',hχ,hunique⟩ :=
      star_determinant_constituent T hd K hK hP hr hδ ht hw x
    obtain ⟨H,hH,hpos⟩ :=
      star_determinant_hermitian T hd K hK hP hr hδ ht hx hx₀ hJ hμ hw hχ
    refine ⟨S,hS,C.determinant_series_admissible hd T hδ K hP hr hS,ho,J,hJ,hq,hχ,
      C.determinant_lowest hD hK ht hJ hμ hw,hμ',hunique,
      C.determinant_kernel_action p' hK hD hn K.linearlyReductive hJ hμ hw,H,hH,hpos,?_⟩
    intro hout ε hs he
    obtain ⟨τ,hτ,hN,hE⟩ := C.determinant_exterior hd K.algebraicPoints hK hn ht hw hs he
    exact ⟨τ,hE,hN,determinant_negative_of_spectrum T hd K hK hP hr hδ ht hx hx₀ hJ hμ hw
      hχ hout H hH hpos hs he τ hτ hN⟩
  rintro ⟨μ,hw,_⟩
  exact htype.mp ⟨μ,hw⟩

end ClassicalFPP.ABPTV
