import SharedGK.Modules.Basic
import AlgebraicFPP.DiscretePlaneExtremal

noncomputable section
open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000

namespace ClassicalFPP.OrdinaryInduction
open SectionFour.RealPlane

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation]

namespace DiscretePlaneTensorRealization

variable {X : Representations P} {k : I → ℕ}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}

variable (R : DiscretePlaneTensorRealization X k plane compact chi)

/-- Matrix entries on the isotropic basis, with the positive weight first. -/
def planeEntry (p : B →ₐ[ℂ] ℂ) (i : I) (t s : Bool) : ℂ :=
  p (compact i (planeOrthogonalGenericMatrix (if t then 0 else 1) (if s then 0 else 1)))

theorem atPoint_basis (p : B →ₐ[ℂ] ℂ) (u : I → Bool × ℕ) :
    atPoint p X.coaction (R.basis u) =
      ∑ t : I → Bool, (p (chi : B) * ∏ i, planeEntry (compact := compact) p i
        (t i) (u i).1 ^ (k i + 2 * (u i).2)) • R.basis (fun i ↦ (t i, (u i).2)) := by
  change LinearMap.tensorComponent p.toLinearMap (X.coact (R.basis u)) = _
  rw [R.coaction, map_sum]
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod,
    planeOrthogonalPowerCoefficient, map_pow, planeEntry]

include R in
theorem atPoint_eq_of_same_data (p q : B →ₐ[ℂ] ℂ)
    (hc : p (chi : B) = q (chi : B))
    (hm : ∀ i s t, planeEntry (compact := compact) p i s t =
      planeEntry (compact := compact) q i s t) :
    atPoint p X.coaction = atPoint q X.coaction := by
  apply R.basis.ext
  intro u
  simp only [R.atPoint_basis, hc, hm]

include R in
theorem action_eq_of_same_planes (Y Z : g)
    (h : ∀ i, plane i Y = plane i Z) : X.action Y = X.action Z := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact R.action_eq_zero_of_plane_projections _ fun i ↦ by rw [map_sub, h, sub_self]

/-- One coefficient in the tensor product of all positive strings. -/
def positiveComponent (n : I → ℕ) : Dual ℂ X.V :=
  R.basis.coord (fun i ↦ (true,n i))

private theorem component_basis (n : I → ℕ) (t : I → Bool) (m : I → ℕ) :
    R.positiveComponent n (R.basis (fun i ↦ (t i,m i))) =
      if t = (fun _ ↦ true) ∧ m = n then 1 else 0 := by
  have h : (fun i ↦ (t i,m i)) = (fun i ↦ (true,n i)) ↔
      t = (fun _ ↦ true) ∧ m = n := by
    simp only [funext_iff, Prod.mk.injEq, forall_and]
  simp only [positiveComponent, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, h]

theorem component_point_basis (n : I → ℕ) (p : B →ₐ[ℂ] ℂ) (u : I → Bool × ℕ) :
    R.positiveComponent n (atPoint p X.coaction (R.basis u)) =
      if (fun i ↦ (u i).2) = n then
        p (chi : B) * ∏ i, planeEntry (compact := compact) p i true (u i).1 ^ (k i + 2 * n i)
      else 0 := by
  rw [R.atPoint_basis, map_sum, Finset.sum_eq_single (fun _ ↦ true)]
  · rw [map_smul,R.component_basis,smul_eq_mul]
    by_cases h : (fun i ↦ (u i).2) = n
    · subst n; simp
    simp [h]
  · intro t _ ht
    rw [map_smul,R.component_basis, if_neg (fun h ↦ ht h.1), smul_zero]
  simp

/-- For a monomial plane matrix only one string can contribute. -/
theorem component_of_monomial (hk : ∀ i, 0 < k i) (n : I → ℕ) (p : B →ₐ[ℂ] ℂ)
    (s : I → Bool) (z : I → ℂ)
    (he : ∀ i b, planeEntry (compact := compact) p i true b =
      if s i = b then z i else 0)
    (v : X.V) :
    R.positiveComponent n (atPoint p X.coaction v) =
      (p (chi : B) * ∏ i, z i ^ (k i + 2 * n i)) * R.basis.coord (fun i ↦ (s i,n i)) v := by
  suffices hh : (R.positiveComponent n).comp (atPoint p X.coaction) =
      (p (chi : B) * ∏ i, z i ^ (k i + 2 * n i)) • R.basis.coord (fun i ↦ (s i,n i)) from
    LinearMap.congr_fun hh v
  apply R.basis.ext
  intro u
  rw [LinearMap.comp_apply, R.component_point_basis, LinearMap.smul_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_apply]
  by_cases h : u = (fun i ↦ (s i,n i))
  · subst u; simp [he]
  rw [if_neg h, smul_zero]
  split
  next hm =>
    obtain ⟨j,hj⟩ : ∃ i, s i ≠ (u i).1 := by
      by_contra! heq
      exact h (funext fun i ↦ Prod.ext (heq i).symm (congrFun hm i))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [he, if_neg hj, zero_pow (by have := hk j; omega)]
  rfl

#print axioms action_eq_of_same_planes
#print axioms atPoint_eq_of_same_data
#print axioms component_of_monomial
end DiscretePlaneTensorRealization
end ClassicalFPP.OrdinaryInduction
