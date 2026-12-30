import AlgebraicFPP.StarDeterminantSeries
import AlgebraicFPP.StarDeterminantHermitian

/-! The actual simple subquotient, its form and the assertion of Lemma 8.1. -/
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
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- Lemma 8.1 in the normalized minimal series. The constituent is
determined up to isomorphism by the occurrence of the determinant
character. One normalized invariant Hermitian form suffices for every
permitted exterior-square direction. -/
theorem lemma81_determinant_series (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) (hout : Λ.OutsideFPP) :
    ∃ S : Representations.{0} P.pairCoordinates,
      C.IsDeterminantSeries hd K hP hr t x μ S ∧ μ.OccursOnce S.coaction ∧
      ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧
        μ.Occurs (inCoordinates R J).coaction ∧ μ.OccursOnce (inCoordinates R J).coaction ∧
        (∀ M : HC.{0} R.pair, Simple M → M.obj.IsSubquotient S →
          μ.Occurs (inCoordinates R M).coaction → Nonempty (M ≅ J)) ∧
        ∃ H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ, HermitianOn R J H ∧
          (∀ u : μ.isotypic (inCoordinates R J).coaction, u.val ≠ 0 → 0 < (H u u).re) ∧
          ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ε*t ≤ 0 →
            ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
              ∃ v : τ.isotypic (inCoordinates R J).coaction, (H v v).re < 0 := by
  obtain ⟨S,hS,ho,J,hJ,hq,hμ,hμ',hχ,hunique⟩ :=
    star_determinant_constituent T hd K hK hP hr hδ ht hw x
  obtain ⟨H,hH,hpos⟩ :=
    star_determinant_hermitian T hd K hK hP hr hδ ht hx hn hJ hμ hw hχ
  refine ⟨S,hS,ho,J,hJ,hq,hμ,hμ',?_,H,hH,hpos,?_⟩
  · intro M hM hm hu
    exact hunique M hM hu (C.determinant_subquotient_character hd T hδ hK K hP hr hS
      (J := M) hm)
  intro ε hs he
  exact lemma81 T hd K hK hP hr hδ ht hx hn hJ hμ hw hχ Λ hc hout H hH hpos hs he

end ClassicalFPP.ABPTV
