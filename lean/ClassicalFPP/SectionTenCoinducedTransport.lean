import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.AlgebraicCohomology

/-! Coinduction under a Lie algebra isomorphism at fixed compact group. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule SectionFour

variable {A g h l m : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]
  {P₀ : GKCoordinates A l} [P₀.Presentation] {Q₀ : GKCoordinates A m} [Q₀.Presentation]
  {j : h ≃ₗ⁅ℂ⁆ g} {j₀ : m ≃ₗ⁅ℂ⁆ l}

local notation "a" => BialgEquiv.refl ℂ A

variable (u : Identifies P Q (BialgEquiv.refl ℂ A) j) (hA : AlgebraicPointsSeparate A)

theorem coact_fixed (X : Representations.{0} P) : (u.pull hA X).coact = X.coact := by
  rw [u.coact]
  change (TensorProduct.map LinearMap.id (LinearMap.id (M := A) (R := ℂ))).comp X.coact = _
  rw [TensorProduct.map_id,LinearMap.id_comp]

include u in
theorem tangent_fixed (t : AlgebraicGroupLieAlgebra ℂ A) : j (Q.inclusion t) = P.inclusion t := by
  refine (u.tangent t).trans ?_
  change P.inclusion (coordinateTangentMap (BialgHom.id ℂ A) t) = _
  rw [coordinateTangentMap_id]
  rfl

include u in
theorem inverse : Identifies Q P (a) j.symm where
  tangent t := by
    apply j.injective
    change j _ = j _
    rw [LieEquiv.apply_symm_apply,u.tangent_fixed]
    change P.inclusion t = P.inclusion (coordinateTangentMap (BialgHom.id ℂ A) t)
    rw [coordinateTangentMap_id]
    rfl
  adjoint p x := by
    apply j.injective
    change j _ = j _
    rw [LieEquiv.apply_symm_apply]
    change _ = j (atPoint p Q.adjoint (j.symm x))
    rw [u.adjoint,LieEquiv.apply_symm_apply]
    rfl

/-- The counit still satisfies its universal property after identifying
the ambient and the parabolic Lie algebras. -/
theorem coinduced (u₀ : Identifies P₀ Q₀ (a) j₀) (f : l →ₗ⁅ℂ⁆ g) (k : m →ₗ⁅ℂ⁆ h)
    (he : ∀ x, j (k x) = f (j₀ x))
    {Z : Representations.{0} P₀} {M : Representations.{0} P} (hM : Representations.IsCoinduced f Z M) :
    Representations.IsCoinduced k (u₀.pull hA Z) (u.pull hA M) := by
  obtain ⟨e,⟨he₁,he₂⟩,hlift⟩ := hM
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · intro x v
    change e (M.action (j (k x)) v) = Z.action (j₀ x) (e v)
    rw [he,he₁]
  · rw [u.coact_fixed hA M,u₀.coact_fixed hA Z]
    exact he₂
  intro Y b hb
  let X := u.inverse.pull hA Y
  have hb' : Representations.IntertwinesRestriction f LinearMap.id X Z b := by
    constructor
    · intro x v
      obtain ⟨z,rfl⟩ := j₀.surjective x
      change b (Y.action (j.symm (f (j₀ z))) v) = Z.action (j₀ z) (b v)
      rw [← he,LieEquiv.symm_apply_apply]
      exact hb.1 z v
    dsimp only [X]
    rw [u.inverse.coact_fixed hA Y]
    have hy := hb.2
    rw [u₀.coact_fixed hA Z] at hy
    exact hy
  obtain ⟨c,⟨hc,hc'⟩,hc₀⟩ := hlift X b hb'
  refine ⟨c,⟨⟨?_,?_⟩,hc'⟩,?_⟩
  · intro x v
    have hx := hc.1 (j x) v
    change c (Y.action (j.symm (j x)) v) = M.action (j x) (c v) at hx
    rw [LieEquiv.symm_apply_apply] at hx
    exact hx
  · rw [u.coact_fixed hA M]
    have hy := hc.2
    dsimp only [X] at hy
    rw [u.inverse.coact_fixed hA Y] at hy
    exact hy
  intro d hd
  apply hc₀
  refine ⟨⟨?_,?_⟩,hd.2⟩
  · intro x v
    have hx := hd.1.1 (j.symm x) v
    change d (Y.action (j.symm x) v) = M.action (j (j.symm x)) (d v) at hx
    rw [LieEquiv.apply_symm_apply] at hx
    exact hx
  dsimp only [X]
  rw [u.inverse.coact_fixed hA Y]
  have hy := hd.1.2
  rw [u.coact_fixed hA M] at hy
  exact hy

end ClassicalFPP.SectionTen.Identifies
