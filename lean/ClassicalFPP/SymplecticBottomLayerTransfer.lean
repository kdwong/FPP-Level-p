import ClassicalFPP.SectionFourTransfer
import AlgebraicFPP.HCBottomLayerApplications
import ClassicalFPP.SectionFiveTransfer

open Langlands.HarishChandra

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
  (H : ABPTV.InvariantHermitianForm (P := P) R X) (hH : H.Nondegenerate)
  (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
  (σ : LeviCompactType B) (τ : CompactType A₀) (Δ : C.Weight)
  (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
  (hξ : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight + Δ))
  (hτ : D.IsHighestWeight τ (I.weight + Δ))
  (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction)
  (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
  (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0)

include h23 hH hb hσ hξ hτ hopposite

namespace SectionFour

/-- The two-increase branch of Lemma 4.2. The compact identification
of the horizontal-strip Pieri rule gives the ambient neighbor, and
Theorem 2.3 transfers the two signs from the selected Levi. -/
theorem two_increases_first_level_of_theorem23 {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (i j : Fin n) (hij : i < j)
    (hdom : Antitone (fun k ↦ μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0)))
    (hstrip : μ j < μ i) (hweight : C.compactDominant (I.weight + Δ))
    (pieri : IsHorizontalTwoStrip μ (fun k ↦ μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0)) →
      D.IsNeighbor I.lowestType τ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel R D X) :=
  I.first_level_indefinite h23 H hH b hb σ τ Δ hσ hξ hweight hτ
    (pieri (horizontalTwoStrip_of_two_increases μ hμ i j hij hdom hstrip)) u v hopposite

end SectionFour

namespace SectionFive

/-- The additional nonnegativity wall in Lemma 5.1 and the resulting
transfer through Theorem 2.3. The compact tensor occurrence and the
identification of the two rows with the compact weights are explicit. -/
theorem lowered_row_first_level_of_theorem23 {p q : ℕ} (α : Weight (p + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β) (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i))
    (hweight : (∀ j, 0 ≤ (α j : ℤ) - if j = i then 1 else 0) →
      C.compactDominant (I.weight + Δ)) (hneighbor : D.IsNeighbor I.lowestType τ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel R D X) :=
  I.first_level_indefinite h23 H hH b hb σ τ Δ hσ hξ
    (hweight (lowering_nonnegative_above_one hα hβ i hshift hc)) hτ hneighbor u v hopposite

end SectionFive
end ClassicalFPP
