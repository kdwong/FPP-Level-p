import AlgebraicFPP.UnitaryBalancedEvaluation
import AlgebraicFPP.UnitaryAngularByUnits

/-! The complementary angular eigenspace and the two-row trace. -/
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
  {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Fin d.length → Bool}

/-- The prescribed angular character on all compact blocks other than $k$. -/
def offAngular (b : Fin d.length → Bool) (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Submodule ℂ V where
  carrier := {v | ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) →
    (∀ i j, (Q.order i).1 = k ∨ (Q.order j).1 = k → Q.splitCoordinates x.val i j = 0) →
    ρ x v = (d.orient b).angularTrace 0 (C.lie x.val) • v}
  zero_mem' := by intro x hx hoff; simp
  add_mem' := fun hv hw x hx ho ↦ by rw [map_add,hv x hx ho,hw x hx ho,smul_add]
  smul_mem' := fun z _ hv x hx ho ↦ by rw [map_smul,hv x hx ho,smul_comm z]

theorem units_offAngular (s t : ℂ) (i j : Fin (r)) (v : V)
    (hv : v ∈ Q.offAngular k b ρ) :
    Q.units k ρ s t i j v ∈ Q.offAngular k b ρ := by
  intro x hx hoff
  have he : ⁅x,Q.definiteUnit k s t i j⁆ = 0 := by
    apply Subtype.ext
    apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
      Q.splitCoordinates.injective)
    dsimp only
    rw [LieSubalgebra.coe_bracket,LieEquiv.map_lie,Q.split_definiteUnit,
      commute_off d Q.order k _ hoff]
    exact (map_zero Q.splitCoordinates).symm
  have hc := LieHom.map_lie ρ x (Q.definiteUnit k s t i j)
  rw [he,map_zero,Ring.lie_def,eq_comm,sub_eq_zero] at hc
  have e := LinearMap.congr_fun hc v
  rw [Module.End.mul_apply,Module.End.mul_apply,hv x hx hoff,map_smul] at e
  exact e

theorem angular_of_row_scalars (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) {v : V} (hv : v ∈ Q.offAngular k b ρ)
    (hp : Scalar (Q.units k ρ s s) (rowExponent d k b s) v)
    (hq : Scalar (Q.units k ρ (-s) (-s)) (rowExponent d k b (-s)) v) :
    Q.AngularVector b ρ v := by
  refine Q.angular_vector_of_units k hb hs ?_ ?_ hv
  · intro i j
    rw [Q.oriented_definite_weight k b hs]
    change Q.units k ρ s s i j v = _
    rw [hp i j]
    split <;> simp [rowExponent]
  intro i j
  rw [Q.oriented_definite_weight k b (show (-s)*(-s) = 1 by simpa using hs)]
  change Q.units k ρ (-s) (-s) i j v = _
  rw [hq i j]
  split <;> simp [rowExponent]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
