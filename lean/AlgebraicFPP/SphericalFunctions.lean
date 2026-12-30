import AlgebraicFPP.SphericalCompactPicture

/-! The compact realization of an ordinary spherical principal series. -/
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

/-- Regular functions on the homogeneous space of left cosets. -/
def leftInvariantFunctions (R : P.Presentation) (M : Subgroup R.K) : Submodule ℂ (ℂ ⊗[ℝ] A) where
  carrier := {f | ∀ m ∈ M, ∀ k, R.point (m * k) f = R.point k f}
  zero_mem' := by intro m _ k; rw [map_zero,map_zero]
  add_mem' := by
    intro f g hf hg m hm k
    rw [map_add,map_add,hf m hm,hg m hm]
  smul_mem' := by
    intro z f hf m hm k
    rw [map_smul,map_smul,hf m hm]

/-- Restriction to the compact group identifies the induced module
with the regular functions on the compact homogeneous space, with
the compact group acting by right translations. -/
structure CompactInduction (R : P.Presentation) (M : Subgroup R.K) (X : GK.{0} R.pair) where
  restriction : X.V ≃ₗ[ℂ] leftInvariantFunctions R M
  right : ∀ (k g : R.K) x, R.point k (restriction (X.compactAction g x)).val =
    R.point (k * g) (restriction x).val

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

def embed : X.V →ₗ[ℂ] (B₀) :=
  (leftInvariantFunctions R M).subtype.comp F.restriction.toLinearMap

/-- Evaluation at the identity. -/
def value : Module.Dual ℂ X.V := (R.point 1).toLinearMap.comp F.embed

theorem injective : Function.Injective F.embed :=
  fun _ _ h ↦ F.restriction.injective (Subtype.ext h)

theorem value_at (k : R.K) (v : X.V) :
    F.value (X.compactAction k v) = R.point k (F.embed v) := by
  have h := F.right 1 k v
  rw [one_mul] at h
  exact h

theorem ext {x y : X.V} (h : ∀ k, R.point k (F.embed x) = R.point k (F.embed y)) :
    x = y := by
  apply F.injective
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  exact h k

theorem separates (x y : X.V)
    (h : ∀ k, F.value (X.compactAction k x) = F.value (X.compactAction k y)) :
    x = y :=
  F.ext fun k ↦ by rw [← F.value_at,← F.value_at,h]


include F in
/-- Compact multiplicities are finite. Evaluation on a finite compact type
identifies its space of intertwiners with a subspace of the dual type. -/
theorem finite_multiplicities : R.pair.group.FiniteMultiplicities X.compactAction := by
  intro U _ _ _ τ _ _
  let v : τ.IntertwiningMap X.compactAction →ₗ[ℂ] Module.Dual ℂ U :=
    { toFun := fun f ↦ F.value.comp f.toLinearMap
      map_add' := fun f g ↦ by
        ext u
        exact map_add F.value (f u) (g u)
      map_smul' := fun a f ↦ by
        ext u
        exact map_smul F.value a (f u) }
  apply Module.Finite.of_injective v
  intro f g h
  ext u
  apply F.separates
  intro k
  change F.value (X.compactAction k (f u)) = F.value (X.compactAction k (g u))
  rw [← f.isIntertwining _ _ k u,← g.isIntertwining _ _ k u]
  exact LinearMap.congr_fun h (τ k u)

def spherical : X.V :=
  F.restriction.symm ⟨1,by intro m _ k; rw [map_one,map_one]⟩

theorem spherical_embed : F.embed F.spherical = 1 := by
  change (F.restriction (F.restriction.symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]

theorem spherical_value : F.value F.spherical = 1 := by
  change R.point 1 (F.embed F.spherical) = 1
  rw [F.spherical_embed,map_one]

theorem translate (k : R.K) (x : X.V) :
    F.embed (X.compactAction k x) =
      atPoint (R.point k) (inferInstance : TauCeti.Comodule ℂ (B₀) (B₀)) (F.embed x) := by
  apply R.separates
  intro p
  obtain ⟨g,rfl⟩ := R.point_surjective p
  rw [regular_eval_atPoint]
  change _ = (R.pointsEquiv g * R.pointsEquiv k).ofConv _
  rw [← map_mul]
  exact F.right g k x

theorem fixed (k : R.K) : X.compactAction k F.spherical = F.spherical := by
  apply F.ext
  intro g
  have h : R.point g (F.embed (X.compactAction k F.spherical)) =
      R.point (g * k) (F.embed F.spherical) := F.right g k _
  rw [h,F.spherical_embed,map_one,map_one]

end CompactInduction
end SectionNine
end ClassicalFPP
