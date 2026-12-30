import AlgebraicFPP.Symplectic.VariationTensor
import ClassicalFPP.SectionThreeUnitaryRay

/-! Projection of the two ordinary actions onto a fixed compact type. -/

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

namespace CompactVariation
open UnitaryBlockDatum Matrix

variable {A g W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] [AddCommGroup W] [Module ℂ W]
    {S : Representations.{0} P} (D : CompactVariation S W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (u : V →ₗ[ℂ] S.V) (ι : (Fin n → ℂ) →ₗ[ℂ] S.V)
    (w : U →ₗ[ℂ] (g ⊗[ℂ] V)) (π : Module.End ℂ U)

/-- The two projected actions have opposite first variations along
the real ray. This only uses that the image of the projected tensor
is in the specified compact space. -/
theorem projected_actions (hi : Function.Injective ι)
    (mem : ∀ s t z, tensorAction (S := S) u (D.act s t) (w (π z)) ∈ LinearMap.range ι)
    (M : Ray → Matrix (Fin n) (Fin n) ℂ)
    (operators : ∀ t : Ray, ∃ T : D.series true (t.val : ℂ) ⟶ D.series false (-(t.val : ℂ)),
      (∀ v, D.transported T (u v) = u v) ∧
      ∀ x, D.transported T (ι x) = ι (M t *ᵥ x)) :
    ∃ (pos neg : Ray → U →ₗ[ℂ] (Fin n → ℂ)) (δ : U →ₗ[ℂ] (Fin n → ℂ)),
      (∀ z, ι (δ z) = tensorAction (S := S) u D.derivative (w (π z))) ∧
      (∀ t z, M t *ᵥ pos t z = neg t z) ∧
      (∀ t z, pos t z = pos origin z + (t.val : ℂ) • δ z) ∧
      ∀ t z, neg t z = neg origin z - (t.val : ℂ) • δ z := by
  obtain ⟨q,hq⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p (s : Bool) (t : ℂ) :=
    q.comp ((tensorAction (S := S) u (D.act s t)).comp (w.comp π))
  have inc (s : Bool) (t : ℂ) (z : U) :
      ι (p s t z) = tensorAction (S := S) u (D.act s t) (w (π z)) := by
    obtain ⟨x,hx⟩ := mem s t z
    change ι (q (tensorAction (S := S) u (D.act s t) (w (π z)))) = _
    have qx : q (ι x) = x := LinearMap.congr_fun hq x
    rw [← hx,qx]
  let δ := q.comp ((tensorAction (S := S) u D.derivative).comp (w.comp π))
  have lin (s : Bool) (t : ℂ) (z : U) : p s t z = p s 0 z + t • δ z := by
    change q (tensorAction (S := S) u (D.act s t) (w (π z))) = _
    rw [D.tensor_affine,map_add,map_smul] <;> rfl
  refine ⟨fun t ↦ p true (t.val : ℂ),fun t ↦ p false (-(t.val : ℂ)),δ,?_,?_,?_,?_⟩
  · intro z
    have e := inc true 1 z
    rw [lin,one_smul,map_add,inc,D.tensor_affine u true 1,one_smul] at e
    exact add_left_cancel e
  · intro t z
    obtain ⟨T,h₀,h₁⟩ := operators t
    apply hi
    rw [← h₁,inc,inc]
    exact D.tensor_intertwines u T h₀ _
  · intro t z
    simpa only [origin,Complex.ofReal_zero] using lin true (t.val : ℂ) z
  intro t z
  simpa only [origin,Complex.ofReal_zero,neg_zero,neg_smul,sub_eq_add_neg] using
    lin false (-(t.val : ℂ)) z

end CompactVariation
end ClassicalFPP.OrdinaryInduction
