import ClassicalFPP.ComplexMomentsExpansion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Rational continuation for a locally finite compact action. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {a : ℝ} {x y : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P T : Module.End ℂ V} {u : ℕ → ℕ → V}

/-- Every vector is contained in a common finite-dimensional invariant
subspace for the two operators. -/
def FiniteOrbits (P T : Module.End ℂ V) : Prop :=
  ∀ v, ∃ W : Submodule ℂ V, v ∈ W ∧ FiniteDimensional ℂ W ∧
    (∀ w ∈ W, P w ∈ W) ∧ ∀ w ∈ W, T w ∈ W

theorem continued_dual (ha : 0 ≤ a) (hx : Regular (a+1) x) (hy : Regular (a+1) y)
    (hf : FiniteOrbits P T) (J : ℕ → ℕ → Module.Dual ℂ V)
    (h : Recurs a P.dualMap T.dualMap J) :
    ∃! φ : Module.Dual ℂ V, ∀ v, Value x y (fun m n ↦ J m n v) (φ v) := by
  have hv (v : V) : ∃ z : ℂ, Value x y (fun m n ↦ J m n v) z := by
    obtain ⟨W,hw,hfin,hp,ht⟩ := hf v
    letI := hfin
    let u (m n : ℕ) : Module.Dual ℂ W := (J m n).comp W.subtype
    have hu : Recurs a (P.restrict hp).dualMap (T.restrict ht).dualMap u := by
      constructor
      · ext w
        exact LinearMap.congr_fun h.base w.val
      · intro m n
        ext w
        exact LinearMap.congr_fun (h.right m n) w.val
      intro m n
      ext w
      exact LinearMap.congr_fun (h.left m n) w.val
    obtain ⟨b,hb⟩ := finite_value ha hx hy hu
    exact ⟨b ⟨v,hw⟩, hb (Module.Dual.eval ℂ W ⟨v,hw⟩)⟩
  choose f h₀ using hv
  let φ : Module.Dual ℂ V :=
    { toFun := f
      map_add' v w := (h₀ (v+w)).unique (((h₀ v).add (h₀ w)).congr
        fun m n ↦ (map_add (J m n) v w).symm)
      map_smul' c w := (h₀ (c • w)).unique (((Value.const x y c).mul (h₀ w)).congr
        fun m n ↦ (map_smul (J m n) c w).symm) }
  refine ⟨φ,h₀,fun ψ hψ ↦ ?_⟩
  exact LinearMap.ext fun v ↦ (hψ v).unique (h₀ v)

end ClassicalFPP.ComplexMoments
