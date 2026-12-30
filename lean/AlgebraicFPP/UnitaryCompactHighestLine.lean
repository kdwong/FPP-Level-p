import AlgebraicFPP.UnitaryCompactSelfAdjoint
import AlgebraicFPP.PieriFlatWeights

/-! The full compact highest line for the block grading and rowwise refinements. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

structure HighestLine (C : UnitaryMatrixCoordinates F) (τ : CompactType A)
    (μ : UnitaryWeight p q) (x : Vᶜ τ) : Prop where
  ne : x ≠ 0
  diagonal : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = Matrix.diagonal a →
    typeLie τ T x = (∑ i, μ.matrixEntry i * a i) • x
  upper : ∀ T (i j : I), i < j → C.compactMatrixMap T = single i j 1 →
    typeLie τ T x = 0

variable {μ : UnitaryWeight p q} {x : Fin τ.dim → ℂ}

theorem highest_line (hc : C.HasStandardCompactTypes) (hμ : μ.IsDominantIntegral) :
    ∃ x, C.HighestLine (F.compactType μ hμ) μ x := by
  obtain ⟨x,hx,he,hu⟩ := C.highest_units hc μ hμ
  exact ⟨x,hx,he,hu⟩

theorem HighestLine.grade (h : C.HighestLine τ μ x)
    (r : (I) → ℝ) (T : K)
    (ht : C.compactMatrixMap T = Matrix.diagonal (fun i ↦ (r i : ℂ)))
    (hr : ∀ i j, row p q i = row p q j → i < j → r j ≤ r i)
    (hw : ∀ i j, row p q i = row p q j → r i = r j → μ.matrixEntry i = μ.matrixEntry j) :
    HighestGrade (typeLie τ T) (∑ i, μ.matrixEntry i * (r i : ℂ)) x :=
  matrix_highest_grade C.compactMatrixMap C.compactMatrixMap_injective
    (typeLie τ) (row p q) r μ.matrixEntry
    (fun X ↦ (C.compactMatrixMap_range _).mp ⟨X,rfl⟩) C.compact_unit hr hw T ht
    x h.ne h.diagonal h.upper (C.compact_generates τ x h.ne)

theorem HighestLine.height (h : C.HighestLine τ d.lowestWeight x)
    (hd : d.IsValid) (T : K) (ht : C.compactMatrixMap T = heightMatrix d) :
    HighestGrade (typeLie τ T)
      (∑ i, d.lowestWeight.matrixEntry i * (blockHeight d i : ℂ)) x :=
  h.grade _ T ht (d.height_antitone hd) d.lowest_on_equal_height

theorem HighestLine.equal_weight (h : C.HighestLine τ μ x)
    (T : K) (i j : I) (he : C.compactMatrixMap T = single i j 1) (hne : i ≠ j)
    (hw : μ.matrixEntry i = μ.matrixEntry j) : typeLie τ T x = 0 := by
  rcases lt_or_gt_of_ne hne with hij|hij
  · exact h.upper T i j hij he
  obtain ⟨U,hu⟩ := C.compact_unit j i (C.compact_unit_row T i j he).symm
  apply opposite_unit_kills C.compactMatrixMap C.compactMatrixMap_injective
    (typeLie τ) hne.symm hu he h.ne (h.upper U j i hij hu)
  intro D hD
  rw [← diagonal_single,← diagonal_single,diagonal_sub] at hD
  rw [h.diagonal D _ hD]
  simp only [mul_sub,Finset.sum_sub_distrib]
  simp [Pi.single_apply,hw]

end UnitaryMatrixCoordinates

end ClassicalFPP
