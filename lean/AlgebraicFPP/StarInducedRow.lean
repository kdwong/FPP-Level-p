import AlgebraicFPP.StarCompleteRow
import ClassicalFPP.SectionEightOrdinarySpectrum
import ClassicalFPP.SectionEightFullInducedComparison

/-! Reduction of the full retained row to the infinitesimal character of split induction. -/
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
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) {X : HC.{0} (ambient P ha)}
  (C : StarCoordinates D n) {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {J : PositiveCartan (ℂ ⊗[ℝ] g)}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp
local notation "U" => C.chamber (Sites.shifted_strict hm hp)
local notation "twist₀" => (t : ℝ) / 2

/-- The compact determinant character and the central character of the
ordinary minimal series determine the comparison for a full row. No
irreducibility of the full induced module is required. -/
theorem starWholeSeries_of_inducing_character (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hX : Simple X) (hH : ∃ H, HermitianOn (E) X H)
    (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m)) (W : Longest (S) n t)
    {z : Fin n → ℝ} (T : DiagonalChamber C z)
    {r δ : ℕ} (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (x : Fin (r+1) → ℝ) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x))) :
    StarWholeSeries ha X C μ W := by
  letI := (E)
  refine ⟨T.ordinaryCartan,T.basis,T.ordinaryParameter hd ((t:ℂ)/2) x,T.root_range,hχ,
    r+1,δ,x,residualOrdering hd,hδ,hx,hn,?_,?_⟩
  · intro j
    rw [(W.full_entry (residualOrdering hd j)).1]
    have h := T.ordinary_absolute_spectrum hd hδ x (twist₀) hn j
    have ht : ((twist₀ : ℝ) : ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
    rw [ht] at h
    exact h
  intro hd' ε he
  obtain ⟨_,τ,hτ,ht⟩ := C.permitted_neighbor K.algebraicPoints hK hw W.toRetains hd' he
  refine PlanePosition.whole K hP hD hK hX hτ ?_
  refine C.full_induced_comparison hd T hδ K.algebraicPoints hK K hP hr W hw hx hn
    ?_ hX hχ hl.1 hH ε he τ hτ ht
  intro Y G hG
  exact T.ordinary_infinitesimal_character hd hδ ((t:ℂ)/2) x hK hG

end ClassicalFPP.ABPTV
