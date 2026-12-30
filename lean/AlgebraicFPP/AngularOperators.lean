import SharedGK.Modules.Basic
import AlgebraicFPP.AngularQuotient
import AlgebraicFPP.AngularRootStep

/-! Common parabolic equations with arbitrary operator coefficients. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

open Module

/-- A pair $(Y, T)$ records the equation $e \pi(Y)=T e$ on the inducing fibre. -/
def Operators (P : GKCoordinates A g) [P.Presentation] (W : Type)
    [AddCommGroup W] [Module ℂ W] (C : Set (g × End ℂ W)) : Condition P W :=
  fun X e ↦ ∀ z ∈ C, ∀ v, e (X.action z.1 v) = z.2 (e v)

/-- Bracketing a common parabolic generator with the angular element
gives a common direction which acts trivially on the fibre. -/
def StableOperators (L : g) (C : Set (g × End ℂ W)) : Prop :=
  ∀ z ∈ C, (⁅L,z.1⁆, (0 : End ℂ W)) ∈ C

variable {L : g} {D : Set ℂ} {C : Set (g × End ℂ W)}

/-- The common Levi action may be noncommutative. Only the commutators
with the angular generator must give common annihilating equations. -/
theorem operators_multiplier
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) (h : Weights (X.action L) D)
    (hc : Operators P W C X e) (hs : StableOperators L C) (f : ℂ → ℂˣ) :
    Operators P W C X (e.comp (h.multiplier f)) := by
  let I := {Y : g // (Y, (0 : End ℂ W)) ∈ C}
  let M := ⨆ i : I, LinearMap.range (X.action i.val)
  have hm (Y : g) (hy : (Y, (0 : End ℂ W)) ∈ C) (x : X.V) : X.action Y x ∈ M :=
    (le_iSup (fun i : I ↦ LinearMap.range (X.action i.val)) ⟨Y,hy⟩)
      (LinearMap.mem_range_self _ _)
  have hb (Y : g) (x : X.V) :
      X.action L (X.action Y x) - X.action Y (X.action L x) = X.action ⁅L,Y⁆ x := by
    rw [LieHom.map_lie]
    rfl
  have ha : M ≤ M.comap (X.action L) := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x,rfl⟩
    change X.action L (X.action i.val x) ∈ M
    rw [sub_eq_iff_eq_add.mp (hb i.val x)]
    exact M.add_mem (hm _ (hs _ i.property) _) (hm _ i.property _)
  have hk : M ≤ LinearMap.ker e := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x,rfl⟩
    exact hc _ i.property x
  intro z hz x
  exact (h.multiplier_commutes_mod M ha e hk (X.action z.1)
    (fun v ↦ (hb z.1 v).symm ▸ hm _ (hs z hz) v) f x).trans (hc z hz _)

theorem operators_span (S : Set (g × End ℂ W)) (X : Representations.{0} P)
    (e : X.V →ₗ[ℂ] W) :
    Operators P W (Submodule.span ℂ S : Set (g × End ℂ W)) X e ↔ Operators P W S X e := by
  constructor
  · exact fun h z hz ↦ h z (Submodule.subset_span hz)
  intro h z hz
  change z ∈ Submodule.span ℂ S at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero =>
    intro x
    change e (X.action (0 : g) x) = (0 : Module.End ℂ W) (e x)
    simp only [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb =>
    intro x
    change e (X.action (a.1 + b.1) x) = (a.2 + b.2) (e x)
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, LinearMap.add_apply]
  | smul t a _ ha =>
    intro x
    change e (X.action (t • a.1) x) = (t • a.2) (e x)
    rw [map_smul, LinearMap.smul_apply, map_smul, ha, LinearMap.smul_apply]

end ClassicalFPP.OrdinaryInduction.Angular
