import ClassicalFPP.RationalCoinduction

/-! Right adjoints for ordinary induction through an injective Lie map. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation]
  {L : GKCoordinates B g} [S : L.Presentation]
  {H : GKCoordinates B h} [T : H.Presentation]

/-- Rational Lie coinduction along any injective Lie map. The
enveloping adjunction is applied on its range. -/
theorem coinduced_along_embedding (L : GKCoordinates B g) [S : L.Presentation]
    (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j) (W : Representations.{0} H) :
    ∃ M : Representations.{0} L, IsCoinduced j W M := by
  let e := LieEquiv.ofInjective j hj
  let d := W.action.comp e.symm.toLieHom
  let σ := EnvelopingCoinduction.action j.range d
  let ε := EnvelopingCoinduction.counit j.range d
  let r := LinearMap.id (R := ℂ) (M := B)
  let hL := S.preservesBracket
  refine ⟨RationalAdjunction.module W hL σ ε r,
    RationalAdjunction.counit W hL σ ε r,?_,?_⟩
  · apply RationalAdjunction.counit_intertwines W hL σ ε r j
    intro x w
    have he := EnvelopingCoinduction.counit_intertwines j.range d (e x) w
    change ε (σ (j x) w) = W.action (e.symm (e x)) (ε w) at he
    rwa [e.symm_apply_apply] at he
  intro Y f hf
  have h₀ (x : j.range) (w : Y.V) :
      f (Y.action x.val w) = d x (f w) := by
    obtain ⟨a,rfl⟩ := e.surjective x
    change f (Y.action (j a) w) = W.action (e.symm (e a)) (f w)
    rw [e.symm_apply_apply]
    exact hf.1 a w
  apply RationalAdjunction.existsUnique_lift W hL σ ε r j Y f hf
  refine ⟨EnvelopingCoinduction.lift j.range d Y.action f h₀,⟨?_,?_⟩,?_⟩
  · exact EnvelopingCoinduction.lift_intertwines j.range d Y.action f h₀
  · exact LinearMap.ext (EnvelopingCoinduction.counit_lift j.range d Y.action f h₀)
  · intro F hF
    exact EnvelopingCoinduction.lift_unique j.range d Y.action f h₀ hF.1
      (LinearMap.congr_fun hF.2)

/-- Existence of the two right adjoints in the ordinary series. -/
theorem two_right_adjoints (P : GKCoordinates A g) [R : P.Presentation]
    (L : GKCoordinates B g) [L.Presentation] (r : A →ₗ[ℂ] B)
    (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j) (W : Representations.{0} H) :
    ∃ (M : Representations.{0} L) (Z : Representations.{0} P) (f : Z.V →ₗ[ℂ] M.V),
      IsCoinduced j W M ∧ IsZuckerman r M Z f := by
  obtain ⟨M,hM⟩ := coinduced_along_embedding L j hj W
  exact ⟨M,M.zuckermanModule R.preservesBracket r,M.zuckermanCounit R.preservesBracket r,
    hM,M.isZuckerman_zuckermanModule R.preservesBracket r⟩

end Representations

end ClassicalFPP
