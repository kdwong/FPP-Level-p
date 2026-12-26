import ClassicalFPP.SectionFiveQuaternionicOrdinaryCentralDensity
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCartanCommutators

/-! Exact defining-coordinate coefficients of the original ordinary half-density. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "p" => quaternionicResidualOrdinaryParabolic s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "axis" => quaternionicOrdinaryCartanAxis s m
local notation "CC" => quaternionicOrdinaryCartanCoordinates s m

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private theorem relative_parabolic : (R).parabolic = p := rfl

attribute [local irreducible] quaternionicResidualOrdinaryRelativeData
  quaternionicResidualOrdinaryNormalizedData

/-- The sum over paired defining coordinates, with zero residual coefficient. -/
theorem quaternionicOrdinaryPairedCoordinateSum (z : A → ℂ) (t : Fin s → ℂ) :
    (∑ j : A, z j * Sum.elim (fun _ ↦ 0) (Sum.elim t t) j) =
      ∑ i : Fin s, t i * (z (.inr (.inl i)) + z (.inr (.inr i))) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The differential of the original half-density, restricted to the full Cartan. -/
def quaternionicOrdinaryHalfDensityWeight : Module.Dual ℂ h :=
  (N).halfDensity.differential.toLinearMap.comp (quaternionicOrdinaryCartanLift s m).toLinearMap

local notation "δ" => quaternionicOrdinaryHalfDensityWeight s m

private theorem density_zero_of_commutator (H : h)
    (hc : ∃ X Y : p, (⁅X, Y⁆ : p).val = H.val) : (δ) H = 0 := by
  have he := congrArg (fun t : LieSubalgebra ℂ G ↦
    ∃ X Y : t, (⁅X, Y⁆ : t).val = H.val) (relative_parabolic s m)
  obtain ⟨X, Y, hXY⟩ := he.mpr hc
  have hr := quaternionicOrdinaryRadical_trace_cartan s m H ⁅X, Y⁆ hXY
  have ht : LinearMap.trace ℂ (R).radical.V ((R).radical.action ⁅X, Y⁆) = 0 :=
    (congrArg (LinearMap.trace ℂ (R).radical.V) ((R).radical.action.map_lie X Y)).trans
      (LinearMap.trace_lie _ _)
  exact (quaternionicOrdinaryHalfDensity_cartan s m H).trans
    ((congrArg ((1 / 2 : ℂ) * ·) (hr.symm.trans ht)).trans (mul_zero _))

/-- The original half-density vanishes on every residual Cartan coordinate. -/
theorem quaternionicOrdinaryHalfDensityWeight_residual (j : Fin m) :
    (δ) (axis (.inl j)) = 0 :=
  density_zero_of_commutator s m _ (quaternionicOrdinaryResidualAxis_commutator s m j)

private theorem lineCenter_eq_axis_sum (i : Fin s) :
    quaternionicOrdinaryLineCenter s m i = axis (.inr (.inl i)) + axis (.inr (.inr i)) := by
  classical
  apply (CC).injective
  rw [map_add, quaternionicOrdinaryCartanAxis_coordinates, quaternionicOrdinaryCartanAxis_coordinates]
  change (CC) (quaternionicOrdinaryFullCartanParameter s m
    (quaternionicOrdinaryLineCenterCoordinates s m i)) = _
  rw [quaternionicOrdinaryCartanCoordinates_parameter]
  ext (j | (j | j)) <;>
    simp [quaternionicOrdinaryLineCenterCoordinates, Pi.single_apply, eq_comm, apply_ite]

/-- The two defining coordinates in a line have the same half-density
coefficient, namely m+2i+3/2. -/
theorem quaternionicOrdinaryHalfDensityWeight_line (i : Fin s) :
    (δ) (axis (.inr (.inl i))) = (m : ℂ) + 2 * i.val + 3 / 2 ∧
      (δ) (axis (.inr (.inr i))) = (m : ℂ) + 2 * i.val + 3 / 2 := by
  have hd : (δ) (axis (.inr (.inl i))) - (δ) (axis (.inr (.inr i))) = 0 := by
    rw [← map_sub]
    exact density_zero_of_commutator s m _ (quaternionicOrdinaryLineAxisDifference_commutator s m i)
  have hs := quaternionicOrdinaryHalfDensity_lineCenter s m i
  change (δ) (quaternionicOrdinaryLineCenter s m i) = _ at hs
  rw [lineCenter_eq_axis_sum, map_add] at hs
  constructor
  · linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hd
  · linear_combination (1 / 2 : ℂ) * hs - (1 / 2 : ℂ) * hd

/-- The complete half-density on the original full Cartan. The residual
factor contributes zero and each two-dimensional line contributes its trace. -/
theorem quaternionicOrdinaryHalfDensityWeight_apply (H : h) :
    (δ) H = ∑ i : Fin s, ((m : ℂ) + 2 * i.val + 3 / 2) *
      ((CC) H (.inr (.inl i)) + (CC) H (.inr (.inr i))) := by
  classical
  let t (i : Fin s) : ℂ := (m : ℂ) + 2 * i.val + 3 / 2
  let w : A → ℂ := Sum.elim (fun _ ↦ 0) (Sum.elim t t)
  have hw (j : A) : (δ) (axis j) = w j := by
    rcases j with j | (j | j)
    · exact quaternionicOrdinaryHalfDensityWeight_residual s m j
    · exact (quaternionicOrdinaryHalfDensityWeight_line s m j).1
    · exact (quaternionicOrdinaryHalfDensityWeight_line s m j).2
  have hex : (∑ j : A, (CC) H j • axis j) = H := by
    apply (CC).injective
    simp only [map_sum, map_smul, quaternionicOrdinaryCartanAxis_coordinates]
    ext j
    simp [Pi.single_apply]
  calc
    (δ) H = (δ) (∑ j : A, (CC) H j • axis j) := congrArg δ hex.symm
    _ = ∑ j : A, (CC) H j * w j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hw, smul_eq_mul]
    _ = _ := quaternionicOrdinaryPairedCoordinateSum s m ((CC) H) t

end ClassicalFPP.SectionFive
