import AlgebraicFPP.UnitaryDeterminantTransfer
import AlgebraicFPP.UnitaryAngularFunctional
import AlgebraicFPP.UnitaryDefiniteBorel

/-! The determinant transition in an actual balanced unitary block. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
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
theorem definiteUnit_relations {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) {s : ℂ} (hs : s*s = 1) :
    Relations (fun i j ↦ ρ (Q.definiteUnit k (-s) s i j))
      (fun i j ↦ ρ (Q.definiteUnit k s s i j))
      (fun i j ↦ ρ (Q.definiteUnit k (-s) (-s) i j)) := by
  let u := Q.splitCoordinates.toLieHom.comp Q.levi.incl
  have hu : Function.Injective u := fun _ _ e ↦ Subtype.ext (Q.splitCoordinates.injective e)
  have hu' (s t i j) : u (Q.definiteUnit k s t i j) = (a₀).unit s t i j :=
    Q.split_definiteUnit k s t i j
  constructor
  · intro i j l m
    rw [← LieHom.map_lie,← map_zero ρ]
    apply congrArg ρ
    apply hu
    rw [LieHom.map_lie,hu',hu',map_zero]
    exact (a₀).lower_commute hs i j l m
  · intro i j l m
    have he : ⁅Q.definiteUnit k s s i j,Q.definiteUnit k (-s) s l m⁆ =
        if m = i then -Q.definiteUnit k (-s) s l j else 0 := by
      apply hu
      rw [LieHom.map_lie,hu',hu',
        (a₀).right_bracket hs]
      split <;> simp [hu']
    rw [← LieHom.map_lie,he]
    split <;> simp
  intro i j l m
  have he : ⁅Q.definiteUnit k (-s) (-s) i j,Q.definiteUnit k (-s) s l m⁆ =
      if l = j then Q.definiteUnit k (-s) s i m else 0 := by
    apply hu
    rw [LieHom.map_lie,hu',hu',
      (a₀).left_bracket hs]
    split <;> simp [hu']
  rw [← LieHom.map_lie,he]
  split <;> simp

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V} {b : Fin d.length → Bool}

/-- Both definite subgroups act on an angular line by their indicated
determinant powers. -/
theorem definite_scalar (hv : Q.AngularVector b ρ v) {s : ℂ} (hs : s*s = 1) :
    Scalar (fun i j ↦ ρ (Q.definiteUnit k s s i j))
      ((d.leviContent k : ℂ) + (((d.orient b).block k).orientationOffset : ℂ) * s) v := by
  intro i j
  rw [hv _ (Q.definiteUnit_compact k hs i j),Q.oriented_definite_weight k b hs]
  split <;> simp

/-- Lower the greater of the two weights of a parallelogram by one
and raise the other by one. The evaluation coefficient is the product
of all paired exponents of this block. -/
theorem lower_balanced (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hv : Q.AngularVector b ρ v) {s : ℂ} (hs : s*s = 1)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (f : V →ₗ[ℂ] ℂ) (hf : Q.BorelEvaluation ρ f) :
    ∃ L ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry
        (fun i j ↦ ρ (Q.definiteUnit k (-s) s i j)))),
      f (L v) = (∏ i, ((d.block k).exponent i : ℂ)) * f v ∧
      Scalar (fun i j ↦ ρ (Q.definiteUnit k s s i j)) ((d.leviContent k : ℂ) - 1/2) (L v) ∧
      Scalar (fun i j ↦ ρ (Q.definiteUnit k (-s) (-s) i j)) ((d.leviContent k : ℂ) + 1/2) (L v) ∧
      ∀ T : Module.End ℂ V, (∀ i j, ⁅T,ρ (Q.definiteUnit k (-s) s i j)⁆ = 0) → ⁅T,L⁆ = 0 := by
  have hp := Q.definite_scalar k hv hs
  have hq := Q.definite_scalar k hv (s := -s) (by rw [neg_mul_neg,hs])
  rw [ho] at hp
  rw [mul_neg,ho] at hq
  have h := (Q.definiteUnit_relations k ρ hs).transfer hp hq f
    (fun i ↦ ((d.block k).exponent i : ℂ)) (by
      intro i j hij w
      let X := Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j
      let Y : Q.borel := ⟨X.val,Q.triangular_definite k s i j hij⟩
      rw [← map_add,hf X Y rfl,Q.triangular_differential k hb s i j Y rfl]
      split <;> simp)
  rw [show (d.leviContent k : ℂ) + 1/2 - 1 = (d.leviContent k : ℂ) - 1/2 by ring,
    show (d.leviContent k : ℂ) + -(1/2) + 1 = (d.leviContent k : ℂ) + 1/2 by ring] at h
  exact h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
