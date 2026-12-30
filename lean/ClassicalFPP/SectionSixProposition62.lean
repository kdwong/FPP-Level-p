import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSixPositiveChains
import ClassicalFPP.SectionSixDirectionalRows
import ClassicalFPP.SectionSixFactorTransfer
import ClassicalFPP.SectionFourActualUnitarySigns

/-! Proposition 6.2. Transfer at the positive orthogonal blocks. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra ClassicalFPP.SectionFive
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

/-- Position of the unitary factor in the Levi product. The spectator
type and the compact weight identifications concern all occurring
directions, independently of the sign of the forms. -/
def PositiveChain.Located (T : PositiveChain α β ε δ v)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (X : HC.{0} ρP.pair)
    (μ : CompactType A) (h23 : ABPTV.Theorem23Statement P) : Prop :=
  CompactRealization T.F.conjugation ∧
  ∀ (u : UnitaryDirection) (i : Fin T.p) (j : Fin T.q)
    (hτ : (T.d.lowestWeight.shift u i j).IsDominantIntegral),
    (T.F.compactType (T.d.lowestWeight.shift u i j) hτ).Occurs (T.F.representation T.d).coaction →
    ResidualPosition D X μ (integralRows e α β)
      (signedRows e (T.rows.topShift u i) (T.rows.bottomShift u j) - integralRows e α β)
      h23 T.F.conjugation (T.F.representation T.d)
      (T.F.compactType T.d.lowestWeight T.valid.2.2.2.2.2.2)
      (T.F.compactType (T.d.lowestWeight.shift u i j) hτ)

variable (hr : RealRows e) (rule : OrthogonalVectorRule e ε δ)
  (hα : Antitone α) (hβ : Antitone β)
  (hμ : D.IsHighestWeight μ (integralRows e α β))
  (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)

include hr rule hα hβ hμ hlow hH in
/-- Proposition 6.2 for a permitted direction. The compact vector tensor
rule is applied only after both original row inequalities have been proved.
The passage to the ambient Hermitian form uses Theorem 2.3. -/
theorem proposition62 {T : PositiveChain α β ε δ v}
    (loc : T.Located e X μ h23) {u : UnitaryDirection} {i : Fin T.p} {j : Fin T.q}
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
  exact vector_factor_indefinite e hr rule hα hβ hμ hlow H hH up down
    (T.F.irreducible T.d T.valid) (T.F.harishChandra T.d T.valid) loc.1
    (loc.2 u i j hτ occ) ⟨T.H, ⟨x, hx⟩, ⟨y, hy⟩, hop⟩

include hr rule hα hβ hμ hlow hH in
/-- In the absence of first-level indefiniteness, all three positive
chain estimates follow from Proposition 6.2 and the unitary theorems. -/
theorem positive_estimates_of_factors (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {m : ℕ} (hd : m % 2 = (ε + δ) % 2)
    (chains : ∀ i, 0 < integralContents α β ε δ i →
      ∃ T : PositiveChain α β ε δ v, T.Contains i ∧ T.Located e X μ h23)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)) :
    IntegralDatum.PositiveEstimates m (integralContents α β ε δ) v := by
  refine positive_estimates_of_chains hε hδ hα hβ hd ?_
  intro i hi
  obtain ⟨T, hT, loc⟩ := chains i hi
  refine ⟨T, hT, ?_⟩
  intro u j k w
  by_contra ok
  exact hn (proposition62 hr rule hα hβ hμ hlow H hH loc ok w)

end ClassicalFPP.SectionSix
