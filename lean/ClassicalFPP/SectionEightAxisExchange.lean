import ClassicalFPP.SectionEightAxisRotation
import ClassicalFPP.SectionEightRotationStabilizer

/-! Transpositions in the compact action on the split Cartan subspace. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => alternating (Fin n)
local notation "H₀" => ((C.scalarElement : P.k) : 𝔤)
open Active
local notation "G" => Matrix J J ℂ
local notation "A₀" i:arg => C.splitAxis hd i

private theorem commutator_half (K X : G) (h : K * X = -(X * K)) :
    ⁅(2:ℂ)⁻¹ • K,X⁆ = K * X := by
  have e : X * K = -(K * X) := by rw [h,neg_neg]
  rw [Ring.lie_def,Matrix.smul_mul,Matrix.mul_smul,e,smul_neg,sub_neg_eq_add,
    ← add_smul,show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

private theorem commutator_half_twice (K X : G) (h : K * X = -(X * K))
    (h' : K * K * X = -X) :
    ⁅(2:ℂ)⁻¹ • K,⁅(2:ℂ)⁻¹ • K,X⁆⁆ = -X := by
  have e : X * K = -(K * X) := by rw [h,neg_neg]
  have a : K * (K * X) = -((K * X) * K) := by
    rw [Matrix.mul_assoc K X K,e,Matrix.mul_neg,neg_neg]
  rw [commutator_half _ _ h,commutator_half _ _ a,← Matrix.mul_assoc,h']

variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "K₀" => Active.Frame.compact (F) axisTurn

include hab in
/-- The compact rotation interchanges two axes by a half-turn and fixes
each remaining axis pointwise. -/
theorem axis_exchange :
    ∃ Y : P.k, ⁅Y.val,A₀ a + A₀ b⁆ = 0 ∧
      ⁅Y.val,⁅Y.val,A₀ a - A₀ b⁆⁆ = -(A₀ a - A₀ b) ∧
      ∀ j, j ≠ a → j ≠ b → ⁅Y.val,A₀ j⁆ = 0 := by
  let X := C.phi.symm ⟨(K₀),matrix_of_skew _ ((F).compact_skew _)⟩
  have he : C.defining X = K₀ := congrArg Subtype.val (C.phi.apply_symm_apply _)
  have hx : X ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    apply C.defining_injective
    rw [C.defining_theta,he]
    exact (F).compact_fixed _
  let Y : P.k := (2:ℂ)⁻¹ • (⟨X,hx⟩ : P.k)
  have hy : C.defining Y.val = (2:ℂ)⁻¹ • (K₀) := (map_smul C.defining _ X).trans
    (congrArg ((2:ℂ)⁻¹ • ·) he)
  refine ⟨Y,?_,?_,?_⟩
  · apply C.defining_injective
    rw [LieHom.map_lie,map_zero,hy,C.defining_axis_sum hd a b hab,Ring.lie_def,
      Matrix.smul_mul,Matrix.mul_smul,(F).axisTurn_sum,sub_self]
  · apply C.defining_injective
    rw [LieHom.map_lie,LieHom.map_lie,hy,map_neg,C.defining_axis_difference hd a b hab]
    exact commutator_half_twice _ _ (F).axisTurn_anticommutes (F).axisTurn_twice
  intro j ha hb
  let Z := C.defining (A₀ j)
  have hl : (F).axis * Z = 0 := by
    rw [← C.defining_axis_sum hd a b hab,map_add,Matrix.add_mul]
    unfold Z
    rw [C.splitAxis_disjoint hd a j ha,C.splitAxis_disjoint hd b j hb,zero_add]
  have hr : Z * (F).axis = 0 := by
    rw [← C.defining_axis_sum hd a b hab,map_add,Matrix.mul_add]
    unfold Z
    rw [C.splitAxis_disjoint hd j a ha.symm,C.splitAxis_disjoint hd j b hb.symm,zero_add]
  have h₁ : (K₀) * ((F).axis * (F).axis) = K₀ := by
    rw [← Matrix.mul_assoc,(F).axisTurn_sum,Matrix.mul_assoc,(F).axisTurn_sum,
      ← Matrix.mul_assoc,(F).compact_support]
  have h₂ : (K₀) * Z = 0 := by
    rw [← h₁,Matrix.mul_assoc,Matrix.mul_assoc (F).axis (F).axis Z,hl,Matrix.mul_zero,
      Matrix.mul_zero]
  have h₃ : Z * (K₀) = 0 := by
    rw [← (F).compact_support axisTurn,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,
      Matrix.zero_mul,Matrix.zero_mul]
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,hy,Ring.lie_def,Matrix.smul_mul,Matrix.mul_smul]
  exact sub_eq_zero.mpr (congrArg ((2:ℂ)⁻¹ • ·) (h₂.trans h₃.symm))

end ClassicalFPP.SectionEight.StarCoordinates
