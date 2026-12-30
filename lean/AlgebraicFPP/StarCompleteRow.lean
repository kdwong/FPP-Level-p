import AlgebraicFPP.StarSeries
import AlgebraicFPP.StarWholePosition
import ClassicalFPP.SectionEightFullCharacter
import ClassicalFPP.SectionEightDiagonalBasis
import ClassicalFPP.SectionEightIntervalGrading

/-! The case where the whole row is retained. The source of the
comparison is the character of differential $(t/2)\operatorname{tr}$. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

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

/-- It suffices to establish the minimal-series spectrum and the
comparison on the exterior-square neighbors of a character. The Cartan,
the ordering, and the compact types are determined by the given module. -/
theorem starWholeSeries_of_character (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hX : Simple X) (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hw : D.IsHighestWeight μ (C.weight m)) (L : Longest (S) n t)
    (hs : μ.dim = 1 →
      (∀ (H : D.h) (v : Fin μ.dim → ℂ), P.compactRationalAction μ.action H.val v =
        (((t : ℂ) / 2) * ∑ i, C.coords H i) • v) →
      ∀ ν : (U).cartan.DominantRealParameter, ν.centralCharacter = Λ.centralCharacter →
      ∃ (r δ : ℕ) (x : Fin (r+1) → ℝ)
        (e : Fin (r+1) ⊕ (Fin (r+1) ⊕ Fin δ) ≃ Fin n),
        δ ≤ 1 ∧ Antitone x ∧ (∀ i, 0 ≤ x i) ∧
        (∀ j, |((U).basis.repr ν.val.val (e j)).re| =
          SectionEight.entry x δ (twist₀) j) ∧
        ∀ ε, Permitted (S) n t ε → ∀ τ, D.IsHighestWeight τ
          (C.weight (newRow (S) m n t ε)) → D.IsNeighbor μ τ →
          Nonempty (PlaneComparison (E) (P.pairCoordinatesConjugation hP)
            X μ τ x δ (twist₀) (ε : ℝ))) :
    StarWholeSeries ha X C μ L := by
  letI := (E)
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter (U).cartan Λ
  obtain ⟨r,δ,x,e,hδ,hx,hn,hv,hc⟩ :=
    hs (L.character_dimension C K.algebraicPoints hK hw)
      (L.diagonal_action C K.algebraicPoints hK hw) ν hν
  refine ⟨(U).cartan,(U).basis,ν.val.val,(U).root_range,?_,r+1,δ,x,e,hδ,hx,hn,?_,?_⟩
  · change HasInfinitesimalCharacter X.obj.lieAction ν.centralCharacter
    rwa [hν]
  · intro j
    rw [(L.full_entry (e j)).1]
    exact hv j
  intro hd ε he
  obtain ⟨_,τ,hτ,ht⟩ := C.permitted_neighbor K.algebraicPoints hK hw L.toRetains hd he
  exact PlanePosition.whole K hP hD hK hX hτ (hc ε he τ hτ ht)

end ClassicalFPP.ABPTV
