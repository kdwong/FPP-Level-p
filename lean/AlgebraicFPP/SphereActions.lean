import AlgebraicFPP.SphereColumns
import AlgebraicFPP.SpherePolynomial

/-! Rotation actions and the normalized evaluation equations for the
real rank one subgroup preserving one distinguished axis. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {ι V W : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

local notation "dimK" => (Fintype.card ι : ℂ)

/-- H is the boost in the distinguished direction, Y the remaining
boosts, A the rotations in the planes through this axis and M the
rotations transverse to it. -/
structure PlaneActions (ι V : Type) [AddCommGroup V] [Module ℂ V] where
  H : End ℂ V
  Y : ι → End ℂ V
  A : ι → End ℂ V
  M : ι → ι → End ℂ V

namespace PlaneActions

variable (P : PlaneActions ι V)

def omega : End ℂ V :=
  -(∑ i, (P.A i).comp (P.A i)) -
    (1/2 : ℂ) • ∑ i, ∑ j, (P.M i j).comp (P.M i j)

theorem omega_apply (x : V) : P.omega x =
    -(∑ i, P.A i (P.A i x)) - (1/2 : ℂ) • ∑ i, ∑ j, P.M i j (P.M i j x) := by
  simp only [omega,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.comp_apply]

/-- Commutators in the rotation algebra, with its compact Casimir
normalized as the negative sum of squares. -/
structure CasimirRelations : Prop where
  skew : ∀ i j, P.M i j = -P.M j i
  bracket : ∀ i j x, P.A i (P.A j x) - P.A j (P.A i x) = P.M i j x
  compact : ∀ i x, P.omega (P.A i x) = P.A i (P.omega x)
  transverse : ∀ i j x, P.omega (P.M i j x) = P.M i j (P.omega x)
  longitudinal : ∀ x, P.omega (P.H x) - P.H (P.omega x) =
    dimK • P.H x - (2 : ℂ) • ∑ i, P.Y i (P.A i x)
  lateral : ∀ i x, P.omega (P.Y i x) - P.Y i (P.omega x) =
    (2-dimK) • P.Y i x + (2 : ℂ) • P.H (P.A i x) -
      (2 : ℂ) • ∑ j, P.M i j (P.Y j x)

variable (B : ι → ι → End ℂ W) (a : ℂ)

/-- The two quadratic identities hold both for the trivial and the
spin coefficients on the transverse rotation algebra. -/
structure FibreRelations : Prop where
  skew : ∀ i j, B i j = -B j i
  squares : ∀ w, (∑ i, ∑ j, B i j (B i j w)) = -(dimK*a) • w
  contraction : ∀ (w : ι → W) i, (∑ j, B i j (∑ k, B j k (w k))) =
    ((2-dimK)/2) • (∑ j, B i j (w j)) + a • w i

/-- The evaluation map intertwines the transverse rotations. -/
def Equivariant (e : V →ₗ[ℂ] W) : Prop :=
  ∀ i j v, e (P.M i j v) = B i j (e v)

/-- Equations for either parabolic. The parameter t is twice the
normalized parameter and the sign r is 1 or -1. -/
def Evaluates (t r : ℂ) (e : V →ₗ[ℂ] W) : Prop :=
  P.Equivariant B e ∧ (∀ v, e (P.H v) = ((t+r*dimK)/2) • e v) ∧
    ∀ i v, e (P.Y i v) = r • e (P.A i v)

def mixed (e : V →ₗ[ℂ] W) (i : ι) (x : V) : W :=
  ∑ j, B i j (e (P.A j x))

theorem shift_compact (h : P.CasimirRelations) (c : ℂ) (i : ι) (v : V) :
    shift P.omega c (P.A i v) = P.A i (shift P.omega c v) := by
  rw [shift_apply, shift_apply, h.compact, map_sub, map_smul]

theorem shift_equivariant (h : P.CasimirRelations) (c : ℂ)
    {e : V →ₗ[ℂ] W} (he : P.Equivariant B e) :
    P.Equivariant B (e.comp (shift P.omega c)) := by
  intro i j v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,shift_apply,h.transverse,
    ← map_smul, ← map_sub, he, shift_apply]

theorem compact_eigen (h : P.CasimirRelations) {c : ℂ} {v : V}
    (hv : P.omega v = c • v) (i : ι) : P.omega (P.A i v) = c • P.A i v := by
  rw [h.compact, hv, map_smul]

end PlaneActions
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
