import AlgebraicFPP.UnitaryLeviDeterminant
import AlgebraicFPP.UnitaryAngularComplement

/-! Commutators with the image of the lowering algebra in the enveloping algebra. -/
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
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

/-- Commutation with the individual entries implies commutation with
any element of the algebra of lowering operators. -/
theorem lowering_commutes {s : ℂ} {a : Uₗ}
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (x : g) (hx : ∀ i j, ⁅x,(Q.definiteUnit k (-s) s i j).val⁆ = 0) :
    ⁅ιₐ x,Q.leviToAmbient a⁆ = 0 := by
  rw [Ring.lie_def,sub_eq_zero]
  change Commute (ιₐ x) (Q.leviToAmbient a)
  induction hm using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hy
    change Commute (ιₐ x) (Q.leviToAmbient (ιₗ (Q.definiteUnit k (-s) s i j)))
    rw [Q.leviToAmbient_ι]
    have h := congrArg (ιₐ) (hx i j)
    rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero] at h
    exact h
  | algebraMap c => rw [Q.leviToAmbient.commutes]; exact (Algebra.commutes c _).symm
  | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb

/-- Commutators of the image of the determinant with the two
definite factors give opposite determinant characters. -/
theorem lowering_brackets {s : ℂ} (hs : s*s = 1) {a : Uₗ}
    (ha : IsDeterminant (Q.loweringEntries k s) a) :
    (∀ i j, ⁅ιₐ (Q.definiteUnit k s s i j).val,Q.leviToAmbient a⁆ =
      if i = j then -Q.leviToAmbient a else 0) ∧
    (∀ i j, ⁅ιₐ (Q.definiteUnit k (-s) (-s) i j).val,Q.leviToAmbient a⁆ =
      if i = j then Q.leviToAmbient a else 0) := by
  let ρ := (Algebra.lmul ℂ (Uₐ)).toLieHom.comp ((ιₐ).comp Q.levi.incl)
  have hd := ha.map Q.leviToAmbient
  simp only [loweringEntries,leviToAmbient_ι] at hd
  exact hd.brackets (P := fun i j ↦ ιₐ (Q.definiteUnit k s s i j).val)
    (Q := fun i j ↦ ιₐ (Q.definiteUnit k (-s) (-s) i j).val)
    (Q.definiteUnit_relations k ρ hs)

/-- Operators belonging to other blocks commute with the lowering
algebra of the given block. -/
theorem lowering_off {s : ℂ} {a : Uₗ}
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (x : g)
    (hoff : ∀ i j, (Q.order i).1 = k ∨ (Q.order j).1 = k → Q.splitCoordinates x i j = 0) :
    ⁅ιₐ x,Q.leviToAmbient a⁆ = 0 := by
  apply Q.lowering_commutes k hm x
  intro i j
  apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
    Q.splitCoordinates.injective)
  dsimp only
  rw [LieEquiv.map_lie,Q.split_definiteUnit,commute_off d Q.order k _ hoff,map_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
