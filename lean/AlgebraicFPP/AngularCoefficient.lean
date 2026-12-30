import AlgebraicFPP.AngularChamber

/-! Change of the presentation of the compact coefficient. -/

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
open scoped Pointwise
variable (𝔞 : LieSubalgebra ℂ g)

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
    {W' : Type} [AddCommGroup W'] [Module ℂ W']
    (r' : A →ₐ[ℂ] B') (d' : TauCeti.Comodule ℂ B' W')
    (e : W ≃ₗ[ℂ] W')

/-- The two compact groups have the same image on complex points. -/
def SameImage (r : A →ₐ[ℂ] B) (r' : A →ₐ[ℂ] B') : Prop :=
  (∀ k : B →ₐ[ℂ] ℂ, ∃ l : B' →ₐ[ℂ] ℂ, k.comp r = l.comp r') ∧
  (∀ l : B' →ₐ[ℂ] ℂ, ∃ k : B →ₐ[ℂ] ℂ, k.comp r = l.comp r')

/-- The identification of the fibres intertwines points above
the same element of the ambient compact group. -/
def Identifies : Prop :=
  ∀ (k : B →ₐ[ℂ] ℂ) (l : B' →ₐ[ℂ] ℂ), k.comp r = l.comp r' →
    ∀ w, e (atPoint k d w) = atPoint l d' (e w)

theorem compact_equiv (hr : SameImage r r') (he : Identifies r d r' d' e)
    (X : Representations.{0} P) (f : X.V →ₗ[ℂ] W) :
    Compact P r d X f ↔ Compact P r' d' X (e.toLinearMap.comp f) := by
  constructor
  · intro hf l v
    obtain ⟨k,hk⟩ := hr.2 l
    change e (f (atPoint (l.comp r') X.coaction v)) = atPoint l d' (e (f v))
    rw [← hk, hf, he k l hk]
  · intro hf k v
    obtain ⟨l,hl⟩ := hr.1 k
    apply e.injective
    rw [he k l hl, hl]
    exact hf l v

theorem chamber_equiv (hr : SameImage r r') (he : Identifies r d r' d' e)
    (μ : Dual ℂ 𝔞) (n : Submodule ℂ g) (X : Representations.{0} P)
    (f : X.V →ₗ[ℂ] W) :
    Chamber P r d 𝔞 μ n X f ↔ Chamber P r' d' 𝔞 μ n X (e.toLinearMap.comp f) := by
  unfold Chamber
  rw [compact_equiv r d r' d' e hr he X f]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro H v
      change e (f (X.action H.val v)) = μ H • e (f v)
      rw [h₁, map_smul]
    · intro Y hy v
      change e (f (X.action Y v)) = 0
      rw [h₂ Y hy, map_zero]
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro H v
      apply e.injective
      rw [map_smul]
      exact h₁ H v
    · intro Y hy v
      apply e.injective
      rw [map_zero]
      exact h₂ Y hy v

/-- A linear identification of the targets carrying all the equations
to one another also carries the universal property of evaluation. -/
theorem Represents.change_target {a : Condition P W} {b : Condition P W'}
    {Y : Representations.{0} P} {f : Y.V →ₗ[ℂ] W'}
    (hf : Represents b Y f)
    (h : ∀ (X : Representations.{0} P) (p : X.V →ₗ[ℂ] W),
      a X p ↔ b X (e.toLinearMap.comp p)) :
    Represents a Y (e.symm.toLinearMap.comp f) := by
  constructor
  · apply (h Y _).mpr
    have he : e.toLinearMap.comp (e.symm.toLinearMap.comp f) = f := by
      ext v
      exact e.apply_symm_apply (f v)
    rw [he]
    exact hf.1
  intro X p hp
  obtain ⟨j,⟨hj,hj'⟩,hu⟩ := hf.2 X _ ((h X p).mp hp)
  refine ⟨j, ⟨hj,?_⟩, ?_⟩
  · ext v
    exact (congrArg e.symm (LinearMap.congr_fun hj' v)).trans (e.symm_apply_apply (p v))
  · rintro k ⟨hk,hk'⟩
    apply hu k
    refine ⟨hk,?_⟩
    ext v
    exact (e.apply_symm_apply (f (k v))).symm.trans (congrArg e (LinearMap.congr_fun hk' v))

theorem represents_chamber_equiv (hr : SameImage r r') (he : Identifies r d r' d' e)
    (μ : Dual ℂ 𝔞) (n : Submodule ℂ g)
    {Y : Representations.{0} P} {f : Y.V →ₗ[ℂ] W'}
    (hf : Represents (Chamber P r' d' 𝔞 μ n) Y f) :
    Represents (Chamber P r d 𝔞 μ n) Y (e.symm.toLinearMap.comp f) :=
  Represents.change_target e hf (chamber_equiv r d 𝔞 r' d' e hr he μ n)

end ClassicalFPP.OrdinaryInduction.Angular
