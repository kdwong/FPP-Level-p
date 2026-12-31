import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSublistCompact
import AlgebraicFPP.PlaneListSpecial
import ClassicalFPP.SectionFourPlaneIsotropicBasis

/-! Orthogonal coordinates of the compact group of a list of real planes. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open OrdinaryGrading.PairedLines Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

variable {n : ℕ} (b : Fin n ↪ Fin r)
  {B' l' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l'] [LieAlgebra ℂ l']
  {P' : GKCoordinates B' l'} [ρ' : P'.Presentation] {Y : Representations.{0} P'}
  {p' : Fin n → l' →ₗ⁅ℂ⁆ planeLie}
  {c' : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B'}
  {χ' : GroupLike ℂ B'} (U : DiscretePlaneTensorRealization Y (k ∘ b) p' c' χ')

local notation "s" => Fin n × Bool
local notation "t" => Fin r × Bool
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)

/-- In the orthogonal basis the summands are the coordinate planes. The
discrete series uses the two isotropic eigenvectors of the circle. -/
structure StandardProduct (R : ProductCoordinates p c) (χ : GroupLike ℂ B) : Prop where
  trivial : χ.val = 1
  block : ∀ t₀, IsPlaneBlock (R.lieMap t₀)
  compact : ∀ q, IsPlaneBlock (R.pointMap q)
  orth : ∀ q, (R.pointMap q)ᵀ * (R.pointMap q) = 1
  matrix : ∀ q : Gp B, ∀ i, planeOrthogonalGenericMatrix.map (q.ofConv.comp (c i).toAlgHom) =
    planeIsotropicChangeInverse * corner i (R.pointMap q) * planeIsotropicChange

theorem expand_corner (X : Matrix (s) (s) ℂ) (i : Fin n) :
    corner (b i) (expandBlock b X) = corner i X := by
  ext u v
  exact expand_on b X (i,decide (u=1)) (i,decide (v=1))

theorem expand_corner_off (X : Matrix (s) (s) ℂ) (j : Fin r) (hj : j ∉ Set.range b) :
    corner j (expandBlock b X) = 0 := by
  ext u v
  exact expand_off b X (j,decide (u=1)) hj (j,decide (v=1))

theorem extend_corner (X : Matrix (s) (s) ℂ) (i : Fin n) :
    corner (b i) (extendBlock b X) = corner i X := by
  ext u v
  exact extend_on b X (i,decide (u=1)) (i,decide (v=1))

theorem extend_corner_off (X : Matrix (s) (s) ℂ) (j : Fin r) (hj : j ∉ Set.range b) :
    corner j (extendBlock b X) = 1 := by
  ext u v
  exact (extend_off b X (j,decide (u=1)) hj (j,decide (v=1))).trans
    (by fin_cases u <;> fin_cases v <;> simp [one_apply])

variable (R : ProductCoordinates p c) (R' : ProductCoordinates p' c')
    (hR : StandardProduct R χ) (hR' : StandardProduct R' χ')

theorem cut_expansion (v : l) (t₁ : l') (he : R.lieMap v = expandBlock b (R'.lieMap t₁))
    (z : Z.V) : cutTensor T b U (Z.action v z) =
      (Y.action t₁).rTensor (ExteriorSpace b) (cutTensor T b U z) := by
  apply cutTensor_lie T b U v t₁ _ _ z
  · intro i
    rw [R.proj,he,expand_corner,R'.proj]
  intro j hj
  rw [R.proj,he,expand_corner_off b _ j hj,map_zero]

include hR hR' in
theorem cut_extension (hk : ∀ i, 0 < k i) (q : Gp B) (q' : Gp B')
    (he : R.pointMap q = extendBlock b (R'.pointMap q'))
    (z : Z.V) : cutTensor T b U (atPoint q.ofConv Z.coaction z) =
      (atPoint q'.ofConv Y.coaction).rTensor (ExteriorSpace b) (cutTensor T b U z) := by
  refine cutTensor_point T b U hk _ _ ?_ ?_ ?_ z
  · rw [hR.trivial,hR'.trivial,map_one,map_one]
  · intro i
    rw [hR.matrix,hR'.matrix,he,extend_corner]
  intro j hj
  rw [hR.matrix,he,extend_corner_off b _ j hj,mul_one,planeIsotropicChange_inverse_mul]

#print axioms cut_extension
#print axioms cut_expansion
end PlaneTensor
end ClassicalFPP.SectionSeven
