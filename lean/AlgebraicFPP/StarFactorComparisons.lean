import AlgebraicFPP.StarOrderedCharacter
import ClassicalFPP.SectionEightCharacterSpectrum
import ClassicalFPP.SectionSixDominantCharacter
import SharedGK.LowestTypes.AlgebraicActions

/-! The ordinary series for an occurring compact character in a Levi factor. -/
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
local notation "S" => Sites.ofWeight m hm hp
local notation "twist₀" => (t:ℝ)/2

/-- The ordered exponents account for the prescribed Cartan parameter,
with multiplicities. Each permitted exterior-square comparison takes
place on the given simple module. -/
theorem star_factor_comparisons (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hX : Simple X)
    (hH : ∃ H, HermitianOn R X H) (ho : μ.Occurs (inCoordinates R X).coaction)
    (hw : D.IsHighestWeight μ (C.weight m)) (W : Longest (S) n t)
    {z : Fin n → ℝ} (T : DiagonalChamber C z)
    {r δ : ℕ} (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (ψ : T.ordinaryCartan.rootSystem.rootSpan ℝ)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction (T.ordinaryCartan.centralCharacter ψ.val)) :
    ∃ (x : Fin (r+1) → ℝ) (e : Fin (r+1) ⊕ (Fin (r+1) ⊕ Fin δ) ≃ Fin n),
      Antitone x ∧ (∀ i, 0 ≤ x i) ∧
      (∀ k, |(T.basis.repr ψ.val (e k)).re| = SectionEight.entry x δ (twist₀) k) ∧
      ∀ ε, Permitted (S) n t ε → ∃ τ, D.IsHighestWeight τ
        (C.weight (newRow (S) m n t ε)) ∧ Nonempty
          (PlaneComparison R (P.pairCoordinatesConjugation hP) X μ τ x δ (twist₀) (ε:ℝ)) := by
  have hocc := (μ.occurs_iff_containsType (inCoordinates R X)).mp ho
  obtain ⟨Λ,hΛ⟩ := SectionSix.dominant_character_of_real_weight T.ordinaryCartan ψ
  have hc : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter := by
    rw [hΛ]
    exact hχ
  obtain ⟨x,hx,hn,hxχ⟩ := star_ordered_character C K hK hP Λ hc hocc hw W T hd hδ hr
  have he : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((twist₀:ℝ):ℂ) x) =
      T.ordinaryCartan.centralCharacter ψ.val := by
    have ht : ((twist₀:ℝ):ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
    rw [ht]
    letI : Nontrivial X.obj.V := ((inCoordinates_simple R X).mp hX).1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
    exact AlgHom.ext fun a ↦ smul_left_injective ℂ hv ((hxχ a v).symm.trans (hχ a v))
  obtain ⟨e,hs⟩ := T.ordinary_spectrum_of_character hd hδ (twist₀) x hn ψ.val he
  refine ⟨x,e,hx,hn,hs,?_⟩
  intro ε hε
  obtain ⟨_,τ,hτ,hN⟩ := C.permitted_neighbor K.algebraicPoints hK hw W.toRetains (by omega) hε
  refine ⟨τ,hτ,C.full_induced_comparison hd T hδ K.algebraicPoints hK K hP hr W hw
    hx hn ?_ hX hxχ hocc hH ε hε τ hτ hN⟩
  intro Y G hG
  exact T.ordinary_infinitesimal_character hd hδ ((t:ℂ)/2) x hK hG

end ClassicalFPP.ABPTV
