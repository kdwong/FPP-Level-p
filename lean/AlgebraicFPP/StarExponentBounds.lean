import AlgebraicFPP.StarDeterminantNegative
import ClassicalFPP.SectionEightDeterminantSeriesCharacter
import ClassicalFPP.SectionEightExponentBounds

/-! Necessary inequalities for the unitarizability of the simple
determinant constituent of minimal parabolic induction. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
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
  {x : Fin (r+1) → ℝ} {t : ℤ}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

include T in
/-- The unitary determinant constituent satisfies the successive and
terminal bounds on the reduced-norm exponents, including at singular
parameters and in the case of a single plane. -/
theorem determinant_bounds_of_unitarizable (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {S : Representations.{0} P.pairCoordinates} (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    (hq : X.obj.IsSubquotient S) (hu : IsUnitarizable R X) :
    Exponents.Bounds x δ ((t:ℝ)/2) := by
  apply (Exponents.no_violation_iff hδ ht hx hn).mp
  intro hout
  obtain ⟨H,hpos⟩ := hu
  have hH : HermitianOn R X H.toForm := by
    letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
    letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
    exact ⟨X.obj.isHC_iff.mp X.property,(invariantFormEquiv R X H).property,
      H.nondegenerate_of_positiveDefinite hpos⟩
  have hex : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε*t ≤ 0 := by
    rcases le_total t 0 with h | h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    exact ⟨-1,Or.inr rfl,by simpa using h⟩
  obtain ⟨ε,hs,he⟩ := hex
  obtain ⟨τ,hτ,hN,_⟩ := C.determinant_exterior hd K.algebraicPoints hK
    (by omega) ht hw hs he
  have hχ := C.determinant_subquotient_character hd T hδ hK K hP hr hS (J := X) hq
  obtain ⟨v,hv⟩ := determinant_negative_of_spectrum T hd K hK hP hr hδ ht hx hn hX
    ho hw hχ hout H.toForm hH (fun u h ↦ hpos u.val h) hs he τ hτ hN
  change (H.toForm v.val v.val).re < 0 at hv
  have hne : v.val ≠ 0 := fun h ↦ by simp [h] at hv
  exact hv.not_ge (hpos v.val hne).le

end ClassicalFPP.ABPTV
