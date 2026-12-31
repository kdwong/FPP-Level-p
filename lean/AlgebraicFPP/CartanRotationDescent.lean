import AlgebraicFPP.RotationQuotient
import ClassicalFPP.SectionSixKernelDescent

/-! Descent of the Cartan pair through an algebraic quotient of its compact group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule SectionSix

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (p : Inflation A B)

local notation "U" => ℂ ⊗[ℝ] A
local notation "V" => ℂ ⊗[ℝ] B
local notation "W" => ℂ ⊗[ℝ] g

/-- Every rational action on which the generating central element acts
trivially passes to the quotient on the same vector space. -/
theorem descend_action
    (K : CompactRealization B) (z : V →ₐ[ℂ] ℂ)
    (ker : ∀ k : WithConv (V →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv z)
    {M : Type} [AddCommGroup M] [Module ℂ M] (c : TauCeti.Comodule ℂ V M)
    (hz : ∀ v, atPoint z c v = v) :
    ∃ d : TauCeti.Comodule ℂ U M, corestrictRationalComodule p.pullℂ.toCoalgHom d = c := by
  refine descends_of_kernel p.pullℂ p.injectiveℂ (fun f h ↦ CompactQuotient.regular_descent K p.pull f h) c ?_
  intro k hk v
  rcases ker k hk with rfl | rfl
  · let := c
    exact counit_component v
  · exact hz v

theorem cartan_base (P : CartanPair B g)
    (c : TauCeti.Comodule ℂ U W)
    (he : corestrictRationalComodule p.pullℂ.toCoalgHom c = P.adjoint) :
    ∃ Q : CartanPair A g, P = p.upstairs Q := by
  let j := P.inclusion.comp p.tangent.symm.toLieHom
  let Q : CartanPair A g :=
    { theta := P.theta, isCartan := P.isCartan
      inclusion := j, injective_inclusion := P.injective_inclusion.comp p.tangent.symm.injective
      range_eq_fixed := by
        rw [← P.range_eq_fixed]
        ext x
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨p.tangent.symm y,rfl⟩
        · rintro ⟨y,rfl⟩
          exact ⟨p.tangent y,congrArg P.inclusion (p.tangent.symm_apply_apply y)⟩
      adjoint := c
      adjoint_bracket := by
        let := c
        let t := tensor ℂ U W W
        let := t
        have hf := P.adjoint_bracket
        rw [← he] at hf
        let := corestrictRationalComodule p.pullℂ.toCoalgHom c
        let := tensor ℂ V W W
        obtain ⟨F,hF⟩ := hf
        refine ⟨⟨F.toLinearMap, ?_⟩, hF⟩
        apply (corestrict_colinear_iff p.pullℂ.toCoalgHom p.injectiveℂ t c F.toLinearMap).mp
        rw [corestrict_tensor_eq p.pullℂ c c]
        exact F.map_coact
      adjoint_differential := by
        let := c
        intro T v
        have hd := P.adjoint_differential (p.tangent.symm T) v
        rw [← he] at hd
        have h := corestrict_coactComponent p.pullℂ.toCoalgHom c
          (tangentFunctional V (p.tangent.symm T)) v
        rw [p.differential, p.tangent.apply_symm_apply] at h
        exact h.symm.trans hd }
  refine ⟨Q,?_⟩
  have hj : P.inclusion = j.comp p.tangent.toLieHom := by
    ext x
    exact congrArg P.inclusion (p.tangent.symm_apply_apply x).symm
  cases P
  simp only [upstairs,inflatedCartanPair,Q,CartanPair.mk.injEq]
  exact ⟨trivial,hj,he.symm⟩

end ClassicalFPP.ABPTV.Inflation
