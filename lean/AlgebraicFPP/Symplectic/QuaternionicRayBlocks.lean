import Mathlib.Data.Fin.Tuple.Sort
import AlgebraicFPP.Symplectic.QuaternionicRayOrder
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalSplit

/-! A positive chamber valid on the whole ray and equality of the
eigenspace partitions for its coarse Levi subgroups. -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

namespace ClassicalFPP.SectionFive.QuaternionicDeformationParameters

variable {s m : ℕ} {lam : Fin s → ℕ} (F : QuaternionicDeformationParameters s m lam)
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "v₀" => (⟨0, by simp⟩ : Ray)

theorem exists_ordering_chamber :
    ∃ a : QuaternionicOrdinaryChamber s, (∀ i, a.2 i = 1) ∧ ∀ t : Ray,
      (∀ i, 0 ≤ quaternionicChamberExponents a (F.exponentsAt t.val) i) ∧
      Monotone (quaternionicChamberExponents a (F.exponentsAt t.val)) := by
  let p := Tuple.sort (F.exponentsAt 0)
  refine ⟨(p.symm, fun _ ↦ 1), (fun _ ↦ rfl), fun t ↦ ⟨?_, ?_⟩⟩
  · intro i
    simpa [quaternionicChamberExponents] using F.exponentsAt_nonnegative t.property (p i)
  · intro i j hij
    have h₀ : F.exponentsAt 0 (p i) ≤ F.exponentsAt 0 (p j) :=
      Tuple.monotone_sort (F.exponentsAt 0) hij
    simpa [quaternionicChamberExponents] using (F.ray_order t (p i) (p j)).mpr h₀

variable (positiveChamber : QuaternionicOrdinaryChamber s)
  (hPositiveSigns : ∀ i, positiveChamber.2 i = 1)
local notation "A₀" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "w" => quaternionicOrdinaryCanonicalSplitEigenvalues s m
local notation "c₁" => (fun v ↦ quaternionicChamberExponents positiveChamber (F.exponentsAt v))

include hPositiveSigns in
theorem constant_blocks (u : Ray) (i j : A₀ ⊕ A₀) :
    (w) ((c₁) u.val) i = (w) ((c₁) u.val) j ↔ (w) ((c₁) 0) i = (w) ((c₁) 0) j := by
  let cAt (v : ℝ) := quaternionicChamberExponents positiveChamber (F.exponentsAt v)
  let weights := quaternionicOrdinaryCanonicalSplitWeights s m
  let rayBase := F.extendedValues
  let coordinate : A₀ → Option (Fin s)
    | .inl _ => none
    | .inr (.inl i) => some (positiveChamber.1.symm i)
    | .inr (.inr i) => some (positiveChamber.1.symm i)
  have hWeightCoordinate (v : ℝ) (i : A₀) :
      weights (cAt v) i = rayBase v (coordinate i) := by
    rcases i with z | (i | i)
    · rfl
    · simp [weights, quaternionicOrdinaryCanonicalSplitWeights, cAt,
        quaternionicChamberExponents, hPositiveSigns, rayBase, extendedValues, coordinate]
    · simp [weights, quaternionicOrdinaryCanonicalSplitWeights, cAt,
        quaternionicChamberExponents, hPositiveSigns, rayBase, extendedValues, coordinate]
  have hSignedCoordinate (v : ℝ) (i : A₀ ⊕ A₀) :
      w (cAt v) i = OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (rayBase v) (Sum.map coordinate coordinate i) := by
    rcases i with i | i
    · exact hWeightCoordinate v i
    · exact congrArg Neg.neg (hWeightCoordinate v i)
  have hCoarseRayOrder (u : Ray) (i j : A₀ ⊕ A₀) :
      w (cAt u.val) i ≤ w (cAt u.val) j ↔ w (cAt 0) i ≤ w (cAt 0) j := by
    simpa only [hSignedCoordinate] using
      F.signed_ray_order u (Sum.map coordinate coordinate i) (Sum.map coordinate coordinate j)
  constructor
  · intro h
    exact le_antisymm ((hCoarseRayOrder u i j).mp h.le) ((hCoarseRayOrder u j i).mp h.ge)
  · intro h
    exact le_antisymm ((hCoarseRayOrder u i j).mpr h.le) ((hCoarseRayOrder u j i).mpr h.ge)


end ClassicalFPP.SectionFive.QuaternionicDeformationParameters
