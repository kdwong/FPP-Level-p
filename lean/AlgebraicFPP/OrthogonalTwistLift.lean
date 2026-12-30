import ClassicalFPP.SectionSixCompactCorrection
import ClassicalFPP.OrdinaryOppositeTransport

/-! Twisting a module specified by the universal property of evaluation. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations OrdinaryInduction CategoryTheory SectionFour
set_option quotPrecheck false
section Transport
variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  (p : LieSubalgebra ℂ g) {M : GKCoordinates B p} [M.Presentation]
  (r₀ : A →ₐc[ℂ] B) (S : Representations.{0} P) (W : Representations.{0} M)
  (ev : S.V →ₗ[ℂ] W.V)
  (he : IntertwinesRestriction p.incl r₀.toLinearMap S W ev)
  (lift : ∀ (X : Representations.{0} P) (f : X.V →ₗ[ℂ] W.V),
    IntertwinesRestriction p.incl r₀.toLinearMap X W f →
    ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ev.comp F = f)

local notation "pt" => WithConv (A →ₐ[ℂ] ℂ)

variable (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
  (hi : θ.toLieHom.comp P.inclusion = P.inclusion)
  (ha : (θ.toLieHom.toLinearMap.rTensor A).comp P.adjoint.coact =
    P.adjoint.coact.comp θ.toLieHom.toLinearMap)

local notation "Y" => Representations.inflate (P := P) θ.toLieHom hi ha (S)

include hθ he lift in
private theorem lift_inverse
    (k : pt) (U : (W).V ≃ₗ[ℂ] (W).V)
    (f g : (S).V →ₗ[ℂ] (S).V)
    (hf : (Y).Intertwines (S) f) (hg : (Y).Intertwines (S) g)
    (hF : (ev).comp f = U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)))
    (hG : (ev).comp g = U.symm.toLinearMap.comp ((ev).comp (atPoint k⁻¹.ofConv (S).coaction))) :
    Function.LeftInverse g f := by
  have hf' : (S).Intertwines (Y) f := by
    have hc := hf.2
    rw [inflate_coact] at hc
    refine ⟨fun x v ↦ ?_, ?_⟩
    swap
    · rw [inflate_coact]
      exact hc
    have e : f ((S).action (θ (θ x)) v) = (S).action (θ x) (f v) := hf.1 (θ x) v
    rw [hθ x] at e
    exact e
  let F : (S) ⟶ (Y) := ofMap f hf'
  let G : (Y) ⟶ (S) := ofMap g hg
  have e := comp_evaluation_of_inverse_translations k U F G (ev) (ev) hF (by
    rw [inflate_coaction]
    exact hG)
  obtain ⟨_, _, uniq⟩ := lift (S) (ev) he
  have h := (uniq _ ⟨morphism_intertwines (F ≫ G), e⟩).trans
    (uniq _ ⟨intertwines_id (S), LinearMap.comp_id (ev)⟩).symm
  exact fun x ↦ LinearMap.congr_fun h x

private theorem intertwinesRestriction_inflate_theta (f : S.V →ₗ[ℂ] W.V)
    (h : IntertwinesRestriction (θ.toLieHom.comp p.incl) r₀.toLinearMap S W f) :
    IntertwinesRestriction p.incl r₀.toLinearMap (Y) W f := by
  refine ⟨h.1, ?_⟩
  rw [inflate_coact]
  exact h.2

include hθ hi ha he lift in
/-- A compact conjugate of the involution preserving the parabolic
and the normalized inducing coefficient gives an isomorphism to
the twisted standard module. No irreducibility of the induction
or regularity of its parameter is required. -/
theorem evaluation_twist_of_conjugacy
    (hB : AlgebraicPointsSeparate B) (k : pt) (j : (p) ≃ₗ⁅ℂ⁆ (p))
    (hj : ∀ x, atPoint k.ofConv P.adjoint (θ x.val) = (j x).val)
    (β : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hβ : ∀ q, k * WithConv.toConv (q.comp (r₀).toAlgHom) =
      WithConv.toConv ((β q).comp (r₀).toAlgHom) * k)
    (U : (W).V ≃ₗ[ℂ] (W).V)
    (hU : ∀ x z, U ((W).action (j x) z) = (W).action x (U z))
    (hK : ∀ q z, U (atPoint (β q) (W).coaction z) = atPoint q (W).coaction (U z)) :
    TwistInvariant (S) θ := by
  have hj' (x : p) : atPoint k⁻¹.ofConv P.adjoint (θ x.val) = (j.symm x).val := by
    have e := hj (j.symm x)
    rw [j.apply_symm_apply] at e
    have hc := atPoint_natural (c := P.adjoint) (d := P.adjoint) k.ofConv
      θ.toLieHom.toLinearMap ha (θ (j.symm x).val)
    change atPoint k.ofConv P.adjoint (θ (θ (j.symm x).val)) =
      θ (atPoint k.ofConv P.adjoint (θ (j.symm x).val)) at hc
    rw [hθ _, e] at hc
    rw [← hc, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hβ' (q : B →ₐ[ℂ] ℂ) :
      k⁻¹ * WithConv.toConv (q.comp (r₀).toAlgHom) =
        WithConv.toConv ((β.symm q).comp (r₀).toAlgHom) * k⁻¹ := by
    have h := hβ (β.symm q)
    rw [β.apply_symm_apply] at h
    exact (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, h, mul_inv_cancel_right]))
  have hU' (x : p) (z : (W).V) :
      U.symm ((W).action (j.symm x) z) = (W).action x (U.symm z) := by
    apply U.injective
    simpa only [U.apply_symm_apply, j.apply_symm_apply] using (hU (j.symm x) (U.symm z)).symm
  have hK' (q : B →ₐ[ℂ] ℂ) (z : (W).V) : U.symm (atPoint (β.symm q) (W).coaction z) =
      atPoint q (W).coaction (U.symm z) := by
    apply U.injective
    simpa only [U.apply_symm_apply, β.apply_symm_apply] using (hK (β.symm q) (U.symm z)).symm
  let jθ := θ.toLieHom.comp (p).incl
  have hf := intertwinesRestriction_translate_conjugate hB hB k
    (j' := jθ) (r₀) (r₀) j.toLieHom hj β hβ U.toLinearMap hU hK he
  have hg := intertwinesRestriction_translate_conjugate hB hB k⁻¹
    (j' := jθ) (r₀) (r₀) j.symm.toLieHom hj' β.symm hβ' U.symm.toLinearMap hU' hK' he
  obtain ⟨f, ⟨hf₁, hf₂⟩, _⟩ := lift (Y) _
    (intertwinesRestriction_inflate_theta p r₀ S W θ hi ha _ hf)
  obtain ⟨g, ⟨hg₁, hg₂⟩, _⟩ := lift (Y) _
    (intertwinesRestriction_inflate_theta p r₀ S W θ hi ha _ hg)
  have hl := lift_inverse p r₀ S W ev he lift θ hθ hi ha k U f g hf₁ hg₁ hf₂ hg₂
  have hr := lift_inverse p r₀ S W ev he lift θ hθ hi ha k⁻¹ U.symm g f hg₁ hf₁ hg₂
    (by rw [inv_inv, LinearEquiv.symm_symm]; exact hf₂)
  let T : (S).V ≃ₗ[ℂ] (S).V :=
    { toLinearMap := f, invFun := g, left_inv := hl, right_inv := hr }
  have hk := hf₁.2
  rw [inflate_coact] at hk
  exact ⟨T, hk, hf₁.1⟩

end Transport
end ClassicalFPP.SectionSix
