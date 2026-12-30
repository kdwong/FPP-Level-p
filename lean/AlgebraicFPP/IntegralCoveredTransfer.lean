import ClassicalFPP.SectionSixProposition62
import ClassicalFPP.SectionSevenCoveredPosition

/-! Proposition 6.2 for a product covering of the compact Levi. A finite
common centre is allowed on the two orthogonal summands. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {v : FullIndex a b ε δ → ℝ}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : HC.{0} ρP.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A}
  {h23 : ABPTV.Theorem23Statement P}


/-- Both compact types occur on the same factor of a covering Levi. -/
def PositiveChain.Covered (T : PositiveChain α β ε δ v)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (X : HC.{0} ρP.pair)
    (μ : CompactType A) (h23 : ABPTV.Theorem23Statement P) : Prop :=
  CompactRealization T.F.conjugation ∧
  ∀ (u : UnitaryDirection) (i : Fin T.p) (j : Fin T.q)
    (hτ : (T.d.lowestWeight.shift u i j).IsDominantIntegral),
    (T.F.compactType (T.d.lowestWeight.shift u i j) hτ).Occurs (T.F.representation T.d).coaction →
    SectionSeven.SpinPosition D X μ (integralRows e α β)
      (signedRows e (T.rows.topShift u i) (T.rows.bottomShift u j) - integralRows e α β)
      h23 T.F.conjugation (T.F.representation T.d)
      (T.F.compactType T.d.lowestWeight T.valid.2.2.2.2.2.2)
      (T.F.compactType (T.d.lowestWeight.shift u i j) hτ)


theorem PositiveChain.Located.covered {T : PositiveChain α β ε δ v}
    (h : T.Located e X μ h23) : T.Covered e X μ h23 :=
  ⟨h.1,fun u i j hτ ho ↦ .ordinary (h.2 u i j hτ ho)⟩

variable (hr : RealRows e) (rule : OrthogonalVectorRule e ε δ)
  (hα : Antitone α) (hβ : Antitone β)
  (hμ : D.IsHighestWeight μ (integralRows e α β))
  (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)

include hr rule hα hβ hμ hlow hH in
theorem proposition62_on_cover {T : PositiveChain α β ε δ v}
    (loc : T.Covered e X μ h23) {u : UnitaryDirection} {i : Fin T.p} {j : Fin T.q}
    (ok : T.rows.permitted u i j) (w : T.F.DirectionalWitness T.d T.H u i j) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨h₀, hτ, x, hx, y, hy, _, hneg, hop⟩ :=
    SectionFour.actualUnitary_directional_sign_vectors T.F (T.F.representation T.d)
      T.H T.d.lowestWeight u i j T.normalized.2.2 w
  have occ : (T.F.compactType (T.d.lowestWeight.shift u i j) hτ).Occurs
      (T.F.representation T.d).coaction := by
    by_contra hn
    rw [CompactType.isotypic_eq_bot_of_absent _ _ hn, Submodule.mem_bot] at hy
    subst y
    simp at hneg
  obtain ⟨up, down⟩ := T.rows.vector_neighbors hα hβ u i j hτ ok
  obtain ⟨τ,hτ',hn⟩ := rule α β μ hα hβ hμ _ _ up down
  have eq : integralRows e α β +
      (signedRows e (T.rows.topShift u i) (T.rows.bottomShift u j) - integralRows e α β) =
      signedRows e (T.rows.topShift u i) (T.rows.bottomShift u j) := by abel
  let J := T.F.representation T.d
  apply (loc.2 u i j hτ occ).indefinite H hH hlow (T.F.irreducible T.d T.valid)
    (J.admissible (T.F.harishChandra T.d T.valid)) loc.1
      ⟨T.H,⟨x,hx⟩,⟨y,hy⟩,hop⟩
  · intro B _ _ Q _ C
    rw [eq]
    exact compactDominant_of_real_highest C (hr C _ _) hτ'
  rw [eq]
  exact ⟨τ,hτ',hn⟩

include hr rule hα hβ hμ hlow hH in
/-- In the absence of first-level indefiniteness, all three positive
chain estimates follow from Proposition 6.2 and the unitary theorems. -/
theorem positive_estimates_of_covered (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {m : ℕ} (hd : m % 2 = (ε + δ) % 2)
    (chains : ∀ i, 0 < integralContents α β ε δ i →
      ∃ T : PositiveChain α β ε δ v, T.Contains i ∧ T.Covered e X μ h23)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)) :
    IntegralDatum.PositiveEstimates m (integralContents α β ε δ) v := by
  refine positive_estimates_of_chains hε hδ hα hβ hd ?_
  intro i hi
  obtain ⟨T, hT, loc⟩ := chains i hi
  refine ⟨T, hT, ?_⟩
  intro u j k w
  by_contra ok
  exact hn (proposition62_on_cover hr rule hα hβ hμ hlow H hH loc ok w)

end ClassicalFPP.SectionSix
