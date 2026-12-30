import ClassicalFPP.SectionEightEndTriple
import ClassicalFPP.SectionEightSplitHeights

/-! The rank-one subalgebras attached to different planes commute. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice

def splitPositive (i : Fin r) : 𝔤 := C.positivePlane (planeFirst hd i) (planeSecond hd i)
def splitNegative (i : Fin r) : 𝔤 := C.negativePlane (planeFirst hd i) (planeSecond hd i)
def splitCoroot (i : Fin r) : D.h := C.planeCoroot (planeFirst hd i) (planeSecond hd i)
def splitAxis (i : Fin r) : 𝔤 := C.splitPositive hd i + C.splitNegative hd i

theorem split_triple (i : Fin r) :
    IsSl2Triple ((C.splitCoroot hd i : P.k) : 𝔤) (C.splitPositive hd i) (C.splitNegative hd i) :=
  C.plane_sl2 (planeFirst_ne_planeSecond hd i)

private def planeLabel : J → ℕ :=
  Sum.elim (fun i ↦ i.val / 2) (fun i ↦ i.val / 2)

private def Supported (i : Fin r) (X : 𝔤) : Prop :=
  ∀ a b, (C.phi X).val a b ≠ 0 → planeLabel a = i.val ∧ planeLabel b = i.val

private theorem unit_supported {i : Fin r} (a b : J) (ha : planeLabel a = i.val)
    (hb : planeLabel b = i.val) : C.Supported i (C.phi.symm (R a b)) := by
  have ho (j : J) : planeLabel (opposite j) = planeLabel j := by cases j <;> rfl
  intro k l h
  rw [C.phi.apply_symm_apply] at h
  change (Matrix.single a b (1:ℂ) : Matrix J J ℂ) k l -
    (Matrix.single (opposite b) (opposite a) 1 : Matrix J J ℂ) k l ≠ 0 at h
  by_cases h₁ : a = k ∧ b = l
  · exact ⟨h₁.1 ▸ ha,h₁.2 ▸ hb⟩
  by_cases h₂ : opposite b = k ∧ opposite a = l
  · rw [← h₂.1,← h₂.2,ho,ho]
    exact ⟨hb,ha⟩
  exact (h (by simp [h₁,h₂])).elim

private theorem supported_positive (i : Fin r) : C.Supported i (C.splitPositive hd i) := by
  apply C.unit_supported (.inl (planeFirst hd i)) (.inr (planeSecond hd i))
  · change 2*i.val / 2 = i.val
    omega
  change (2*i.val + 1) / 2 = i.val
  omega

private theorem supported_negative (i : Fin r) : C.Supported i (C.splitNegative hd i) := by
  apply C.unit_supported (.inr (planeSecond hd i)) (.inl (planeFirst hd i))
  · change (2*i.val + 1) / 2 = i.val
    omega
  change 2*i.val / 2 = i.val
  omega

private theorem supported_mul {i j : Fin r} (h : i ≠ j) {X Y : 𝔤}
    (hx : C.Supported i X) (hy : C.Supported j Y) :
    (C.phi X).val * (C.phi Y).val = 0 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h₁ : (C.phi X).val a k = 0
  · rw [h₁,zero_mul]
  by_cases h₂ : (C.phi Y).val k b = 0
  · rw [h₂,mul_zero]
  exact (h (Fin.ext ((hx a k h₁).2.symm.trans (hy k b h₂).1))).elim

private theorem supported_lie {i j : Fin r} (h : i ≠ j) {X Y : 𝔤}
    (hx : C.Supported i X) (hy : C.Supported j Y) : ⁅X,Y⁆ = 0 := by
  apply C.phi.injective
  change C.phi ⁅X,Y⁆ = C.phi 0
  rw [LieEquiv.map_lie,map_zero]
  apply Subtype.ext
  change (C.phi X).val * (C.phi Y).val - (C.phi Y).val * (C.phi X).val = 0
  rw [C.supported_mul h hx hy,C.supported_mul h.symm hy hx,sub_zero]

private theorem supported_commutes {i j : Fin r} (h : i ≠ j) {X : 𝔤}
    (hx : C.Supported i X) :
    ⁅X,C.splitAxis hd j⁆ = 0 ∧ ⁅X,((C.splitCoroot hd j : P.k) : 𝔤)⁆ = 0 := by
  have he := C.supported_lie h hx (C.supported_positive hd j)
  have hf := C.supported_lie h hx (C.supported_negative hd j)
  constructor
  · rw [splitAxis,LieRing.lie_add,he,hf,add_zero]
  rw [← (C.split_triple hd j).lie_e_f,leibniz_lie,he,hf,zero_lie,lie_zero,add_zero]

theorem splitAxis_commute (i j : Fin r) (h : i ≠ j) :
    ⁅C.splitPositive hd i,C.splitAxis hd j⁆ = 0 ∧ ⁅C.splitNegative hd i,C.splitAxis hd j⁆ = 0 :=
  ⟨(C.supported_commutes hd h (C.supported_positive hd i)).1,
    (C.supported_commutes hd h (C.supported_negative hd i)).1⟩

theorem splitCoroot_commute (i j : Fin r) (h : i ≠ j) :
    ⁅C.splitPositive hd i,((C.splitCoroot hd j : P.k) : 𝔤)⁆ = 0 ∧
    ⁅C.splitNegative hd i,((C.splitCoroot hd j : P.k) : 𝔤)⁆ = 0 :=
  ⟨(C.supported_commutes hd h (C.supported_positive hd i)).2,
    (C.supported_commutes hd h (C.supported_negative hd i)).2⟩

end ClassicalFPP.SectionEight.StarCoordinates
