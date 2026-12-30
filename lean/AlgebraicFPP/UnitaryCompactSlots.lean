import AlgebraicFPP.InductionStageTangent
import AlgebraicFPP.UnitaryInductionStage
import AlgebraicFPP.UnitaryCompactUnits
import AlgebraicFPP.UnitaryBlockDiagonal

/-! The compact tangent quotient of an ordered block decomposition. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

/-- Coordinates in the compact tangent quotient. The two indices
belong to the same definite row and to different Levi blocks. -/
abbrev _root_.ClassicalFPP.UnitaryBlockDatum.CompactSlot {p q : ℕ} (d : UnitaryBlockDatum p q) :=
  {u : Fin (p+q) × Fin (p+q) // UnitarySection.row p q u.1 = UnitarySection.row p q u.2 ∧
    d.coordinateBlock u.1 ≠ d.coordinateBlock u.2}

variable (C d) in
def compactSlotMap : P.tangentImage →ₗ[ℂ] (d.CompactSlot → ℂ) where
  toFun X u := C.lie X.val u.val.1 u.val.2
  map_add' X Y := by
    funext u
    change C.lie (X.val + Y.val) _ _ = _
    rw [map_add]
    rfl
  map_smul' z X := by
    funext u
    change C.lie (z • X.val) _ _ = _
    rw [map_smul]
    rfl

variable (C d) in
theorem compactSlotMap_surjective : Function.Surjective (compactSlotMap C d) := by
  intro f
  let Y : M := Matrix.of fun i j ↦
    if h : UnitarySection.row p q i = UnitarySection.row p q j ∧ d.coordinateBlock i ≠ d.coordinateBlock j then
      f ⟨(i,j),h⟩ else 0
  have hm : Y ∈ UnitarySection.compact (UnitarySection.row p q) := by
    intro i j hij
    exact dif_neg fun h ↦ hij h.1
  obtain ⟨x,hx⟩ := (C.compactMatrixMap_range Y).mpr hm
  refine ⟨P.inclusion.rangeRestrict x,?_⟩
  funext u
  change C.compactMatrixMap x u.val.1 u.val.2 = f u
  rw [hx]
  exact dif_pos u.property

theorem compactSlotMap_kernel (x : P.tangentImage) :
    x ∈ Q.stage.compactLeviImage.toSubmodule ↔ compactSlotMap C d x = 0 := by
  rw [Q.stage.mem_compactLeviImage]
  obtain ⟨y,hy⟩ := x.property
  have he : x.val ∈ LinearMap.range Q.ambientPair.inclusion.toLinearMap ↔
      x.val ∈ Q.levi := hy ▸ Q.compact_block y
  change x.val ∈ LinearMap.range Q.ambientPair.inclusion.toLinearMap ↔ _
  rw [he,Q.levi_entries]
  constructor
  · intro h
    exact funext fun u ↦ h u.val.1 u.val.2 u.property.2
  intro h i j hij
  by_cases h' : UnitarySection.row p q i = UnitarySection.row p q j
  · exact congrFun h ⟨(i,j),h',hij⟩
  have hm : C.lie x.val ∈ UnitarySection.compact (UnitarySection.row p q) :=
    (C.compactMatrixMap_range _).mp ⟨y,congrArg C.lie hy⟩
  exact hm i j h'

/-- Identification of the compact tangent quotient with its
off-block matrix entries. -/
def compactSlotEquiv : Q.stage.compactDirections ≃ₗ[ℂ] (d.CompactSlot → ℂ) := by
  let N := Q.stage.compactLeviImage.toSubmodule
  let f := N.liftQ (compactSlotMap C d) (fun x h ↦
    LinearMap.mem_ker.mpr ((Q.compactSlotMap_kernel x).mp h))
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    intro hy
    exact (Submodule.Quotient.mk_eq_zero N).mpr ((Q.compactSlotMap_kernel y).mpr hy)
  intro t
  obtain ⟨x,hx⟩ := compactSlotMap_surjective C d t
  exact ⟨N.mkQ x,hx⟩

theorem compactSlotEquiv_mk (x : P.tangentImage) (u : d.CompactSlot) :
    Q.compactSlotEquiv (Q.stage.compactLeviImage.toSubmodule.mkQ x) u =
      C.lie x.val u.val.1 u.val.2 := rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
