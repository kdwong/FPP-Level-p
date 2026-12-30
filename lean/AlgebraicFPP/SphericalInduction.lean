import ClassicalFPP.SectionNineReciprocity
import AlgebraicFPP.SphericalDifferential

/-! Normalized intertwiners in the compact realization of a spherical
principal series. Only one factorization of the long intertwiner is used. -/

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

/-- Spherical vectors and the compact matrix coefficients of the traceless
diagonal. The differential is taken along the indicated Lie directions. -/
structure SphericalInduction (R : P.Presentation) (τ : CompactType A)
    (ν : Fin (n+1) → ℝ) (d : ℝ) where
  principal : Equiv.Perm (Fin (n+1)) → GK.{0} R.pair
  constant : ∀ σ, (principal σ).V
  coefficients : ∀ σ, Diagonal n →
    (R.action τ.action).IntertwiningMap (principal σ).compactAction
  add : ∀ σ u v w, coefficients σ (u+v) w = coefficients σ u w + coefficients σ v w
  real : ∀ σ (a : ℝ) u w, coefficients σ (a • u) w = (a : ℂ) • coefficients σ u w
  direction : (Fin τ.dim → ℂ) → l
  derivative : ∀ σ w, (principal σ).lieAction (direction w) (constant σ) =
    coefficients σ (sphericalWeight d ν σ) w

namespace SphericalInduction
variable (D : SphericalInduction R τ ν d)

/-- A normalized rank-one integral fixes constants and the coefficients
invariant under the compact subgroup on the two adjacent coordinates. -/
structure Simple (σ : S) (i : Fin n) where
  map : D.principal (exchange σ i) ⟶ D.principal σ
  normalized : GK.linear map (D.constant (exchange σ i)) = D.constant σ
  invariant (v : Diagonal n) (h : v.val i.castSucc = v.val i.succ) (w : Fin τ.dim → ℂ) :
    GK.linear map (D.coefficients (exchange σ i) v w) = D.coefficients σ v w

/-- The rank-one coefficient formula follows from Lie equivariance. -/
theorem simple_coefficient (hd : 0 < d) (hν : Antitone ν) (σ : S)
    (i : Fin n) (hi : Falls σ i) (a : D.Simple σ i) (v : Diagonal n)
    (w : Fin τ.dim → ℂ) :
    GK.linear a.map (D.coefficients (exchange σ i) v w) =
      D.coefficients σ ((SphericalOperators.canonical n hd).simple i
        (ν (σ i.succ) - ν (σ i.castSucc)) v) w := by
  letI := Module.restrictScalars ℝ ℂ (D.principal σ).V
  let f : Diagonal n →ₗ[ℝ] (D.principal σ).V :=
    { toFun := fun y ↦ GK.linear a.map (D.coefficients (exchange σ i) y w)
      map_add' := fun u v ↦ by rw [D.add,map_add]
      map_smul' := fun r u ↦ by rw [D.real,map_smul]; rfl }
  let g : Diagonal n →ₗ[ℝ] (D.principal σ).V :=
    { toFun := fun y ↦ D.coefficients σ y w
      map_add' := fun u v ↦ D.add _ _ _ _
      map_smul' := fun r u ↦ D.real _ _ _ _ }
  refine spherical_transition_of_derivative hd ν hν σ i hi f g
    (fun y hy ↦ a.invariant y hy w) ?_ v
  change GK.linear a.map (D.coefficients _ _ w) = D.coefficients σ _ w
  rw [← D.derivative,GK.lie,a.normalized,D.derivative]

/-- A product of normalized rank-one intertwiners along a reduced word. -/
inductive Reduced : ∀ σ : S, (D.principal (Equiv.refl _) ⟶ D.principal σ) → Prop where
  | first : Reduced (Equiv.refl _) (𝟙 _)
  | step {σ : S} (i : Fin n) (hi : Falls σ i)
      {b : D.principal (Equiv.refl _) ⟶ D.principal (exchange σ i)}
      (hb : Reduced (exchange σ i) b) (a : D.Simple σ i) : Reduced σ (b ≫ a.map)

/-- The formula is independent of the chosen reduced word, even on a wall. -/
theorem reduced_coefficient (hd : 0 < d) (hν : Antitone ν) {σ : S}
    {b : D.principal (Equiv.refl _) ⟶ D.principal σ} (hb : D.Reduced σ b)
    (v : Diagonal n) (w : Fin τ.dim → ℂ) :
    GK.linear b (D.coefficients (Equiv.refl _) v w) =
      D.coefficients σ (normalizedProduct hd σ ν v) w := by
  let F := SphericalOperators.canonical n hd
  change _ = D.coefficients σ (F.normalized σ ν v) w
  induction hb with
  | first =>
    rw [F.identity ν hν]
    rfl
  | @step σ i hi b hb a ih =>
    change GK.linear a.map (GK.linear b (D.coefficients (Equiv.refl _) v w)) = _
    rw [ih,D.simple_coefficient hd hν σ i hi a,F.compose σ i hi ν hν]
    rfl

theorem reduced_constant {σ : S}
    {b : D.principal (Equiv.refl _) ⟶ D.principal σ} (hb : D.Reduced σ b) :
    GK.linear b (D.constant (Equiv.refl _)) = D.constant σ := by
  induction hb with
  | first => rfl
  | @step σ i hi b hb a ih =>
    change GK.linear a.map (GK.linear b (D.constant (Equiv.refl _))) = _
    rw [ih,a.normalized]

end SphericalInduction
end SectionNine
end ClassicalFPP
