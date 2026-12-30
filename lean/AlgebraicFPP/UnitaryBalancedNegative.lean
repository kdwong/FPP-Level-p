import AlgebraicFPP.UnitaryComplementaryAngular
import AlgebraicFPP.BalancedNegativeCoefficient

/-! Negativity for a balanced angular block from the actual inducing differential. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Fin d.length → Bool}

/-- A copy of the first neighboring compact type, given in its matrix
basis. The first row is lowered and the opposite row is raised. -/
def NeighborFamily (b : Fin d.length → Bool) (s : ℂ)
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (t : Fin (r) → Fin (r) → V) : Prop :=
  BalancedTrace.WithLeft (Q.units k ρ (-s) (-s)) (rowExponent d k b (-s)) t 0 ∧
  BalancedTrace.WithoutLeft (Q.units k ρ s s) (rowExponent d k b s) t t ∧
  ∀ i j, t i j ∈ Q.offAngular k b ρ

/-- The first-level calculation on an angular line in a submodule
of an ordinary series. The form may factor through a quotient. -/
theorem balanced_negative (hb : (d.block k).topSize = (d.block k).bottomSize)
    {i : Fin (r)} (hi : BalancedTrace.Boundary (d.block k).exponent i)
    {s : ℂ} (hs : s*s = 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2 - (a : ℂ))
    {v : V} (hv : Q.AngularVector b ρ v)
    (hm : ∀ w, Q.AngularVector b ρ w → ∃ c : ℂ, w = c • v)
    (f : V →ₗ[ℂ] ℂ) (hf : Q.BorelEvaluation ρ f) (he : f v = 1)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hH : ∀ u w, H u w = H w u) (hp : 0 < H v v)
    (hvH : ∀ z : ℂ, H v (z • v) = H v v * z.re)
    (had : ∀ i j u w, H (ρ (Q.definiteUnit k (-s) s i j) u) w =
      -H u (ρ (Q.definiteUnit k s (-s) j i) w)) :
    ∃ t, Q.NeighborFamily k b s ρ t ∧ ∃ i j, H (t i j) (t i j) < 0 := by
  have hs' : (-s)*(-s) = 1 := by simpa using hs
  have ho' : (((d.orient b).block k).orientationOffset : ℂ) * -s =
      1/2 - ((1 - a : ℝ) : ℂ) := by
    push_cast
    rw [mul_neg,ho]
    ring
  have e₁ := Q.balanced_evaluation k hb hs ho hf
  have e₂ := Q.balanced_evaluation k hb hs' ho' hf
  have rb := Q.definiteUnit_relations k ρ hs
  have rc := Q.definiteUnit_relations k ρ hs'
  rw [neg_neg] at e₂ rc
  have hd : v ∈ Q.offAngular k b ρ := fun x hx _ ↦ hv x hx
  have he' : realPart f v = 1 := by
    change (f v).re = 1
    rw [he,Complex.one_re]
  have ht (w : V) (hw : w ∈ Q.offAngular k b ρ)
      (h₁ : Scalar (Q.units k ρ s s) (rowExponent d k b s) w)
      (h₂ : Scalar (Q.units k ρ (-s) (-s)) (rowExponent d k b (-s)) w) :
      H v w = H v v * realPart f w := by
    obtain ⟨c,rfl⟩ := hm w (Q.angular_of_row_scalars k hb hs hw h₁ h₂)
    change H v (c • v) = H v v * (f (c • v)).re
    rw [hvH,map_smul,he,smul_eq_mul,mul_one]
  obtain ⟨t,ht₁,ht₂,ht₃,hneg⟩ := BalancedTrace.negative_matrix_coefficient
    hi ha ha' rb rc (Q.units_offAngular k (-s) s) (Q.units_offAngular k s (-s))
    e₁ e₂ v hd (Q.definite_scalar k hv hs) (Q.definite_scalar k hv hs')
    he' H hH hp had ht
  exact ⟨t,⟨ht₁,ht₂,ht₃⟩,hneg⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
