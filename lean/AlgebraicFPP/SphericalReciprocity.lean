import AlgebraicFPP.SphericalFunctions
import ClassicalFPP.RegularHomTranslation

/-! Compact reciprocity for the spherical principal series. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) (φ : Module.Dual ℂ W)
  (hφ : ∀ m ∈ M, ∀ w, φ (R.action c m w) = φ w)

private theorem eval_matrix (k : R.K) (w : W) :
    letI := c
    R.point k (matrixCoefficient (C := ℂ ⊗[ℝ] A) φ w) = φ (R.action c k w) := by
  letI := c
  rw [R.action_apply]
  exact matrixCoefficient_atPoint c (R.pointsEquiv k) φ w

include hφ in
private theorem matrix_mem (w : W) :
    letI := c
    matrixCoefficient (C := ℂ ⊗[ℝ] A) φ w ∈ leftInvariantFunctions R M := by
  letI := c
  intro m hm k
  rw [eval_matrix c,eval_matrix c,map_mul]
  exact hφ m hm _

/-- The regular matrix coefficient associated to a functional fixed
by the compact part of the inducing Levi. -/
def vector (w : W) : X.V :=
  F.restriction.symm ⟨_,matrix_mem c φ hφ w⟩

theorem value_vector (w : W) (k : R.K) :
    R.point k (F.embed (F.vector c φ hφ w)) = φ (R.action c k w) := by
  change R.point k (F.restriction (F.restriction.symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact eval_matrix c φ k w

/-- Compact reciprocity sends the functional to the intertwining map
given by its regular matrix coefficients. -/
def coefficient : (R.action c).IntertwiningMap X.compactAction := by
  let f : (W) →ₗ[ℂ] X.V :=
    { toFun := F.vector c φ hφ
      map_add' := fun u v ↦ by
        apply F.ext
        intro k
        rw [value_vector,map_add,map_add,map_add,map_add,value_vector,value_vector]
      map_smul' := fun a v ↦ by
        apply F.ext
        intro k
        rw [value_vector,map_smul,map_smul,map_smul,map_smul,value_vector]
        rfl }
  refine ⟨f,fun k ↦ ?_⟩
  apply LinearMap.ext
  intro w
  change F.vector c φ hφ (R.action c k w) =
    X.compactAction k (F.vector c φ hφ w)
  apply F.ext
  intro g
  have e (x : X.V) :
      R.point g (F.embed (X.compactAction k x)) = R.point (g*k) (F.embed x) :=
    F.right g k x
  rw [e,value_vector,value_vector,map_mul]
  rfl

theorem value_coefficient (w : W) :
    F.value (F.coefficient c φ hφ w) = φ w := by
  change R.point 1 (F.embed (F.vector c φ hφ w)) = _
  rw [value_vector,map_one]
  rfl

/-- Evaluation at the identity recovers the functional and determines
the intertwining map. -/
theorem coefficient_unique (f : (R.action c).IntertwiningMap X.compactAction)
    (h : ∀ w, F.value (f w) = φ w) : f = F.coefficient c φ hφ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  change f w = F.coefficient c φ hφ w
  apply F.separates
  intro k
  rw [← f.isIntertwining _ _,← (F.coefficient c φ hφ).isIntertwining _ _,h,
    value_coefficient]

end CompactInduction
end SectionNine
end ClassicalFPP
