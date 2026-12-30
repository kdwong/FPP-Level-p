import AlgebraicFPP.StarDeterminantMoving
import AlgebraicFPP.StarIsotypicSigns
import ClassicalFPP.SectionEightDeterminantExterior
import ClassicalFPP.SectionEightFullInducedComparison

/-! The residual determinant character for a quaternionic orthogonal group. -/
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

/-- Lemma 8.1, with twice the determinant exponent denoted by $t$.
For every allowable sign the stated exterior square has a negative
vector relative to the compact character. The constituent is specified
by occurrence of that character and the infinitesimal character of
ordinary minimal induction. -/
theorem lemma81 (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)))
    (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) (hout : Λ.OutsideFPP)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H)
    (hp : ∀ u : μ.isotypic (Y).coaction, u.val ≠ 0 → 0 < (H u u).re)
    (hs : ε = 1 ∨ ε = -1) (he : ε*t ≤ 0) :
    ∃ τ, C.IsDeterminantExterior hd t ε μ τ ∧ D.IsNeighbor μ τ ∧
      ∃ v : τ.isotypic (Y).coaction, (H v v).re < 0 := by
  have W := determinant_longest (n := n) (by omega) ht
  have h := determinant_permitted (n := n) hs he
  obtain ⟨I,hI⟩ := determinant_moving T hd hδ ht hn Λ hc hout
  obtain ⟨τ,hτ,hN,hE⟩ := C.determinant_exterior hd K.algebraicPoints hK
    (by omega) ht hw hs he
  have hocc := (μ.occurs_iff_containsType (Y)).mp ho
  obtain ⟨M⟩ := C.full_induced_comparison hd T hδ K.algebraicPoints hK K hP hr W hw
    hx hn (fun Z G hG ↦ T.ordinary_infinitesimal_character hd hδ ((t:ℂ)/2) x hK hG)
    hX hχ hocc ⟨H,hH⟩ ε h τ hτ hN
  exact ⟨τ,hE,hN,negative_of_isotypic_product K hP hX (coordinateForm R X H hH)
    hp M.form (M.signs W.twist_bound h.end_value hx hn hI)⟩

end ClassicalFPP.ABPTV
