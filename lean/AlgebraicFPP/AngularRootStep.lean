import AlgebraicFPP.AngularPassage
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module

/-! The equations corresponding to a real simple root of a split group. -/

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

open Complex

def angular (E F : g) : g := (-I) • (E - F)
def raising (H E F : g) : g := H + I • (E + F)
def lowering (H E F : g) : g := H - I • (E + F)

variable {H E F : g}

theorem angular_brackets (ht : IsSl2Triple H E F) :
    ⁅angular E F, raising H E F⁆ = (2 : ℂ) • raising H E F ∧
      ⁅angular E F, lowering H E F⁆ = -(2 : ℂ) • lowering H E F := by
  have he : ⁅E,H⁆ = -((2 : ℂ) • E) := by
    rw [← lie_skew E H, ht.lie_h_e_smul ℂ]
  have hf : ⁅F,H⁆ = (2 : ℂ) • F := by
    rw [← lie_skew F H, ht.lie_lie_smul_f ℂ, neg_neg]
  have hfe : ⁅F,E⁆ = -H := by rw [← lie_skew F E, ht.lie_e_f]
  have h₁ : ⁅angular E F,H⁆ = (2 : ℂ) • I • (E+F) := by
    rw [angular, smul_lie, sub_lie, he, hf]
    module
  have h₂ : ⁅angular E F,I • (E+F)⁆ = (2 : ℂ) • H := by
    rw [angular, lie_smul, smul_lie, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
      sub_lie, lie_add, lie_add, lie_self, lie_self, ht.lie_e_f, hfe]
    module
  constructor
  · rw [raising, lie_add, h₁, h₂]
    module
  · rw [lowering, lie_sub, h₁, h₂]
    module

/-- In addition to the common equations, the coroot H acts by
s+1 and the positive root vector E acts trivially. -/
def Side (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (C : Set (g × ℂ)) (H E : g) (s : ℂ) :
    Condition P W :=
  fun X e ↦ Compact P r d X e ∧ Scalars P W C X e ∧
    (∀ v, e (X.action H v) = (s+1) • e v) ∧ (∀ v, e (X.action E v) = 0)

private theorem pair_equations (a x y t : W) :
    (a + I • (x+y) = t + (-I) • (x-y) ∧ a - I • (x+y) = t - (-I) • (x-y)) ↔
      a = t ∧ x = 0 := by
  constructor
  · rintro ⟨h,k⟩
    have ha : a = t := by
      apply smul_right_injective W (two_ne_zero : (2 : ℂ) ≠ 0)
      change (2 : ℂ) • a = (2 : ℂ) • t
      rw [two_smul, two_smul]
      calc
        a + a = a + I • (x+y) + (a - I • (x+y)) := by abel
        _ = _ := by rw [h,k]; abel
    rw [ha, add_right_inj, neg_smul, ← smul_neg] at h
    have hh := smul_right_injective W I_ne_zero h
    refine ⟨ha, ?_⟩
    apply smul_right_injective W (two_ne_zero : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • x = (2 : ℂ) • (0 : W)
    rw [two_smul, smul_zero]
    calc x + x = (x+y) + (x-y) := by abel
         _ = 0 := by rw [hh, neg_add_cancel]
  · rintro ⟨rfl,rfl⟩
    simp [neg_smul]

theorem side_iff_wall (C : Set (g × ℂ)) (H E F : g) (s : ℂ)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) :
    Side P r d C H E s X e ↔
      Wall P r d C (angular E F) (raising H E F) (lowering H E F) s X e := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  unfold Equations
  simp only [angular, raising, lowering, map_sub, map_add, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  constructor
  · rintro ⟨ha,hb⟩
    have h v := (pair_equations (e (X.action H v)) (e (X.action E v)) (e (X.action F v)) _).mpr ⟨ha v,hb v⟩
    exact ⟨fun v ↦ (h v).1,fun v ↦ (h v).2⟩
  · rintro ⟨ha,hb⟩
    have h v := (pair_equations _ _ _ _).mp ⟨ha v,hb v⟩
    exact ⟨fun v ↦ (h v).1,fun v ↦ (h v).2⟩

/-- A single adjacent root passage, with no restriction on the
dimension of the coefficient space. -/
theorem simple_root_change (C : Set (g × ℂ)) (H E F : g) (s : ℂ) (ht : IsSl2Triple H E F)
    (hr : PreservesLine P r (angular E F)) (hc : Stable (angular E F) C)
    (D : Set ℂ) (hw : ∀ X : Representations.{0} P, Weights (X.action (angular E F)) D)
    (hs : s ∉ exceptional D) :
    Changes (Side P r d C H E s) (Side P r d C (-H) (-F) (-s)) := by
  obtain ⟨hu,hv⟩ := angular_brackets ht
  refine (Changes.of_iff (side_iff_wall (P := P) r d C H E F s)).trans
    ((wall_change r d hu hv hr hc hw hs).trans ?_)
  apply Changes.of_iff
  intro X e
  have h₁ : angular (-F) (-E) = angular E F := by rw [angular, angular, neg_sub_neg]
  have h₂ : raising (-H) (-F) (-E) = -raising H E F := by unfold raising; module
  have h₃ : lowering (-H) (-F) (-E) = -lowering H E F := by unfold lowering; module
  rw [side_iff_wall r d C (-H) (-F) (-E) (-s), h₁, h₂, h₃]

end ClassicalFPP.OrdinaryInduction.Angular
