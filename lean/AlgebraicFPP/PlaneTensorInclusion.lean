import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockCoordinates

/-! A summand of a tensor of discrete series and a residual compact representation. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical Matrix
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
open OrdinaryGrading OrdinaryGrading.OrthogonalPlanes OrdinaryGrading.PairedLines Axes Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

local notation "ι" => Fin r × Bool
local notation "mat" => Matrix (ι) (ι) ℂ
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)

/-- Matrix coordinates of the full group of independent planes. -/
structure ProductCoordinates (p : Fin r → l →ₗ⁅ℂ⁆ planeLie)
    (c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B) where
  lieMap : l →ₗ⁅ℂ⁆ (mat)
  lieRange : ∀ Y, IsPlaneBlock Y → ∃ X, lieMap X = Y
  proj : ∀ X i, p i X = planeTracelessProjection (corner i (lieMap X))
  pointMap : (Gp B) →* (mat)
  pointRange : ∀ Y, IsPlaneBlock Y → Yᵀ * Y = 1 → ∃ q, pointMap q = Y
  det : ∀ q : Gp B, ∀ i,
    q.ofConv (c i planeOrthogonalGenericMatrix.det) = (corner i (pointMap q)).det

variable {A m : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates A m} [ρ₀ : M.Presentation] (X : Representations.{0} M)
    (R : ProductCoordinates p c)
    {J : Type}
    (incl : m →ₗ[ℂ] Matrix J J ℂ)
    (gl : Matrix (Fin r × Bool) (Fin r × Bool) ℂ →ₗ[ℂ] Matrix J J ℂ)
    (lift : WithConv (A →ₐ[ℂ] ℂ) → Matrix (Fin r × Bool) (Fin r × Bool) ℂ → Prop)
    {G : Type} [Group G] (δ : Representation ℂ G W)
    (f : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)

/-- The tensor inclusion on the linear summand, its connected simultaneous
lift, and the commuting compact summand. -/
structure TensorInclusion : Prop where
  inj : Function.Injective f
  lie : ∀ t u, incl t = gl (R.lieMap u) →
    ∀ z, f (X.action t z) = (Z.action u).rTensor W (f z)
  point : ∀ a q, lift a (R.pointMap q) →
    ∀ z, f (atPoint a.ofConv X.coaction z) = (atPoint q.ofConv Z.coaction).rTensor W (f z)
  residual : ∀ g : G, ∃ a : Gp A, (∀ t, incl t ∈ LinearMap.range gl →
      atPoint a.ofConv M.adjoint t = t) ∧
    ∀ z, f (atPoint a.ofConv X.coaction z) = (δ g).lTensor Z.V (f z)

variable (U : TensorInclusion X R incl gl lift δ f)

include U T in
theorem split_zero (v : Fin r → ℝ) (t : m) (ht : incl t = gl (planeDiagonal v)) :
    X.action t = 0 := by
  obtain ⟨z,hz⟩ := R.lieRange (planeDiagonal v) (block_diagonal _)
  have h₀ := T.action_eq_zero_of_plane_projections z (fun i ↦ by
    rw [R.proj,hz,plane_centre])
  apply LinearMap.ext
  intro w
  apply U.inj
  rw [U.lie t z (hz.symm ▸ ht),h₀,LinearMap.rTensor_zero,LinearMap.zero_apply,
    LinearMap.zero_apply,map_zero]

include U in
theorem restricts (rot : Fin r → AlgebraicGroupLieAlgebra ℂ A)
    (ht : ∀ i, incl (M.inclusion (rot i)) = gl ((2:ℂ) • Complex.I • skewUnit (i,true) (i,false)))
    (hrev : ∀ a : Fin r → ℤˣ, (∏ i, a i) = 1 → ∃ w, lift w (reverseMatrix a)) :
    Restricts (p := p) (c := c) X rot δ f := by
  refine ⟨U.inj,?_,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := R.lieRange _ (block_skew i)
    refine ⟨z,fun j ↦ ?_,U.lie _ _ (by rw [ht,hz])⟩
    rw [R.proj,hz,plane_rotation]
  · intro a ha
    obtain ⟨w,hw⟩ := hrev a ha
    obtain ⟨q,hq⟩ := R.pointRange (reverseMatrix a) (block_diagonal _) (reverse_orthogonal a)
    refine ⟨w.ofConv,q.ofConv,fun i ↦ ?_,U.point w q (by rw [hq];exact hw)⟩
    rw [R.det,hq]
    exact reverse_corner a i
  intro g
  obtain ⟨a,ha,hz⟩ := U.residual g
  refine ⟨a,fun i ↦ ρ₀.injective ?_,hz⟩
  rw [← ρ₀.equivariance]
  exact ha _ ⟨_,(ht i).symm⟩

#print axioms split_zero
#print axioms restricts
end PlaneTensor
end ClassicalFPP.SectionSeven
