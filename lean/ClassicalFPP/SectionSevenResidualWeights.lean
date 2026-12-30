import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenRetained
import ClassicalFPP.SectionSevenResidualShift
import ClassicalFPP.SectionSevenTransfer

/-! The compact weights of the inducing representations after
removing the exterior determinant shift. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionSeven

theorem coordinate_of_vanishing {H : Type} [AddCommGroup H] [Module ℂ H]
    {I : Type} (e : Basis I ℂ H) {v w u : H} (he : v = w + u)
    {i : I} (h : e.repr u i = 0) : e.repr w i = e.repr v i := by
  rw [he, map_add,Finsupp.add_apply,h,add_zero]

theorem spin_rows_repr {a b : ℕ} {A g : Type}
    [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
    {D : CompactWeightData P} (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (α : Weight a) (β : Weight b) (i : Fin a ⊕ Fin b) :
    e.repr (spinRows e α β) i = ((Sum.elim α β i : ℕ) : ℂ) + 1/2 := by
  rw [spinRows,shiftedRows,realCoordinateWeightMap_coefficients]
  rcases i with i | j <;> simp

variable {a b ε δ : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {α : Weight a} {β : Weight b} {lam : Dual ℂ D.h}

theorem residual_coordinate (Z : ABPTV.CorrespondingLeviDatum C X (spinRows (e₀) α β) lam)
    (i : Fin a ⊕ Fin b) (hi : ((e₀) i C.compactGrading).re = 0) :
    (e₀).repr Z.lowestWeight i = ((Sum.elim α β i : ℕ) : ℂ) + 1/2 := by
  have hs := exterior_shift_coordinate (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD Q C i hi
  exact (coordinate_of_vanishing (e₀) Z.weight_shift hs).trans (spin_rows_repr (e₀) α β i)

/-- On the entire zero block the corresponding Levi weight is
spin, including the two even half-spin cases in the chosen orientations. -/
theorem minimal_residual_weight (ha : Antitone α) (hb : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (Z : ABPTV.CorrespondingLeviDatum C X (spinRows (e₀) α β) lam)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = contents α β ε δ (.inl i))
    (i : Fin a ⊕ Fin b) (hi : contents α β ε δ (.inl i) = 0) :
    (e₀).repr C.noncompactShift i = 0 ∧ (e₀).repr Z.lowestWeight i = 1/2 := by
  have hz := (hg i).trans hi
  refine ⟨exterior_shift_coordinate (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD Q C i hz,?_⟩
  rw [residual_coordinate P hθ D hD C Z i hz]
  rcases i with i | j
  · simp [(spin_zero_iff (ε := ε) ha hb hδ i).mp hi |>.1]
  simp [(spin_zero_iff (ε := δ) hb ha hε j).mp hi |>.1]

end ClassicalFPP.SectionSeven
