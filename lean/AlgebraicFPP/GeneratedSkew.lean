import AlgebraicFPP.GeneratedBilinear
import ClassicalFPP.TrivialRationalCompactType

/-! A bilinear form preserved by prescribed tangent directions
is preserved by the complex tangent algebra of their real closure. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
variable (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

variable {J V : Type} [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (b : Basis J ℂ V) (M : Matrix J J ℂ)

private theorem skew_iff (F : Module.End ℂ V) :
    LinearMap.toMatrix b b F ∈ skewAdjointMatricesLieSubalgebra M ↔
      ∀ v w, 0 = Matrix.toLinearMap₂ b b M (F v) w + Matrix.toLinearMap₂ b b M v (F w) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, ← isAdjointPair_toLinearMap₂ (b₁ := b) (b₂ := b),
    map_neg, Matrix.toLin_toMatrix]
  constructor
  · intro h v w
    have he := h v w
    rw [LinearMap.neg_apply, map_neg] at he
    exact (eq_neg_iff_add_eq_zero.mp he).symm
  intro h v w
  rw [LinearMap.neg_apply, map_neg]
  exact eq_neg_iff_add_eq_zero.mpr (h v w).symm

private theorem trivial_differential (D : 𝔨) (z : ℂ) :
    letI : TauCeti.Comodule ℂ (B) ℂ := TauCeti.Comodule.trivial
    lieAction ℂ D z = 0 := by
  change LinearMap.tensorComponent (tangentFunctional (B) D) (z ⊗ₜ[ℂ] (1 : B)) = 0
  have h : tangentFunctional (B) D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    simp
  rw [LinearMap.tensorComponent_tmul, h, zero_smul]

include hp in
theorem tangent_skew
    (h :
      letI := d
      ∀ D ∈ S, LinearMap.toMatrix b b (lieAction V D) ∈ skewAdjointMatricesLieSubalgebra M)
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) :
    letI := d
    LinearMap.toMatrix b b (lieAction V (coordinateTangentMap (restrict S) E)) ∈
      skewAdjointMatricesLieSubalgebra M := by
  letI := d
  letI t : TauCeti.Comodule ℂ (B) ℂ := TauCeti.Comodule.trivial
  let L := Matrix.toLinearMap₂ b b M
  have h₀ (D : 𝔨) (hD : D ∈ S) (v w : V) :
      lieAction ℂ D (L v w) = L (lieAction V D v) w + L v (lieAction V D w) :=
    (trivial_differential D _).trans ((skew_iff b M _).mp (h D hD) v w)
  refine (skew_iff b M _).mpr fun v w ↦ ?_
  exact (trivial_differential _ _).symm.trans (tangent_bilinear hp S d d t L h₀ E v w)

end ClassicalFPP.CompactFactor
