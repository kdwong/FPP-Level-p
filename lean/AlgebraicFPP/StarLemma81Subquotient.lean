import AlgebraicFPP.StarLemma81
import ClassicalFPP.SectionEightDeterminantSeriesCharacter

/-! The sign in the actual determinant constituent. -/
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

/-- Lemma 8.1 for a simple subquotient of the ordinary series containing
the determinant character. No hypothesis on its infinitesimal character
or on irreducibility of the full series is needed. -/
theorem lemma81_subquotient (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {S : Representations.{0} P.pairCoordinates} (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    (hq : X.obj.IsSubquotient S)
    (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) (hout : Λ.OutsideFPP)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H)
    (hp : ∀ u : μ.isotypic (Y).coaction, u.val ≠ 0 → 0 < (H u u).re)
    (hs : ε = 1 ∨ ε = -1) (he : ε*t ≤ 0) :
    ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
      ∃ v : τ.isotypic (Y).coaction, (H v v).re < 0 := by
  exact lemma81 T hd K hK hP hr hδ ht hx hn hX ho hw
    (C.determinant_subquotient_character hd T hδ hK K hP hr hS (J := X) hq)
    Λ hc hout H hH hp hs he

end ClassicalFPP.ABPTV
