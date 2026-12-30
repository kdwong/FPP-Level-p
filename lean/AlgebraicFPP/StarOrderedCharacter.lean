import ClassicalFPP.SectionEightFullInducedComparison
import ClassicalFPP.SectionEightOrderedInduction
import ClassicalFPP.SectionEightResidualPieri

/-! Determination of the inducing parameter by occurrence of the compact line. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ} [Nontrivial (Fin n)] {t : ℤ}
  [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}
  (C : StarCoordinates D n) {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {J : PositiveCartan (ℂ ⊗[ℝ] g)}

local notation "S" => Sites.ofWeight m hm hp

/-- Occurrence of the compact character suffices. This form applies
also to a single factor of the selected Levi representation. -/
theorem star_ordered_character (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (ho : X.obj.toJointRepresentation.ContainsType (R.action μ.action))
    (hw : D.IsHighestWeight μ (C.weight m)) (W : Longest (S) n t)
    {z : Fin n → ℝ} (T : DiagonalChamber C z)
    {r δ : ℕ} (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i) :
    ∃ y : Fin (r+1) → ℝ, Antitone y ∧ (∀ i, 0 ≤ y i) ∧
      HasInfinitesimalCharacter X.obj.lieAction
        (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) y)) := by
  obtain ⟨j,hs,ht,hb⟩ := W.direction
  have hj : Permitted (S) n t j := ⟨hs,ht,hb⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨_,τ,hτ,hN⟩ := C.permitted_neighbor K.algebraicPoints hK hw W.toRetains hn hj
  obtain ⟨b,η,hb,hη⟩ := W.toRetains.determinant_character C K.algebraicPoints hK hw
  obtain ⟨e,he⟩ := C.full_exterior_equiv hd K.algebraicPoints hK b η hb W.toRetains hη hn hj hτ hN
  have hs' : (j:ℝ) = 1 ∨ (j:ℝ) = -1 := by rcases hs with rfl|rfl <;> simp
  obtain ⟨Y,F,hF,hF',_⟩ :=
    C.split_induced_family hd T hδ ((t:ℂ)/2) K.algebraicPoints hK K hP hr η hη
      (W.toRetains.character_dimension C K.algebraicPoints hK hw) b hb (j:ℝ) hs' e he
  have hb' (k : R.K) (v : Fin μ.dim → ℂ) :
      b (R.action μ.action k v) = R.point k (η : ℂ ⊗[ℝ] A) * b v := by
    rw [R.action_apply,hb]
  obtain ⟨v,hv,hv'⟩ := eigenvector_of_contains μ.action b η hb' (inCoordinates R X) ho
  exact C.ordered_inducing_parameter hd T hδ ((t:ℂ)/2)
    (stabilizerGroup P (C.splitElement hd) R) η Y F hF (fun x ↦ hF' x x) hK K.linearlyReductive
    (Y := X) v hv hv' Λ hχ

end ClassicalFPP.ABPTV
