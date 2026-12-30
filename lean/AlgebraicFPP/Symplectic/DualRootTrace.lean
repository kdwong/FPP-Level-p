import AlgebraicFPP.Symplectic.PositiveAxisCount

/-! Evaluation of the type-C trace on an arbitrary pair of Cartan elements. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SymplecticSum
open SectionFour

variable {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [AddCommGroup T] [Module ℂ T]

theorem dual_trace (b : Basis I ℂ (Dual ℂ T)) (x a : T)
    (i : I) (hx : ∀ j, b j x = if j = i then 1 else 0)
    (c : I → ℝ) (hp : ∀ j, 0 < c j) (hc : ∀ j, b j a = (c j : ℂ))
    (r : J ↪ Dual ℂ T) (hr : Set.range r = symplecticCoordinateRoots b) :
    (∑ z, if 0 < (r z a).re then r z x else 0) = traceEntry c i := by
  let ev (y : T) : Dual ℂ T →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have ha (j : I) : (ev a (b j)).re = c j := by
    change (b j a).re = _
    rw [hc,Complex.ofReal_re]
  exact root_trace b (ev x) (ev a) i hx (fun j ↦ (hp j).trans_eq (ha j).symm)
    b.injective r r.injective hr c ha

end ClassicalFPP.SymplecticSum
