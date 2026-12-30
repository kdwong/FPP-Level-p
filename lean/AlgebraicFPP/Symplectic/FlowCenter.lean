import AlgebraicFPP.Symplectic.Flow
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Inner automorphisms fixed on the enveloping center. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2000

namespace ClassicalFPP.InnerConjugacy
open CommonPoint

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

/-- The induced automorphism of the enveloping algebra is the identity on
its center. -/
def FixesCenter (f : g ≃ₗ⁅ℂ⁆ g) : Prop :=
  ∀ z : Subalgebra.center ℂ U, envelopingCenterMapOfLieEquiv f z = z

theorem FixesCenter.refl : FixesCenter (g := g) LieEquiv.refl := by
  intro z
  apply Subtype.ext
  change Umap (LieEquiv.refl) z.val = z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_refl]
  rfl

theorem FixesCenter.trans {f h : g ≃ₗ⁅ℂ⁆ g} (hf : FixesCenter f) (hh : FixesCenter h) :
    FixesCenter (f.trans h) := by
  intro z
  have h1 : Umap f z.val = z.val := congrArg Subtype.val (hf z)
  have h2 : Umap h z.val = z.val := congrArg Subtype.val (hh z)
  apply Subtype.ext
  change Umap (f.trans h) z.val = z.val
  rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, AlgEquiv.trans_apply, h1, h2]

theorem FixesCenter.symm {f : g ≃ₗ⁅ℂ⁆ g} (hf : FixesCenter f) : FixesCenter f.symm := by
  intro z
  have h1 : Umap f z.val = z.val := congrArg Subtype.val (hf z)
  apply Subtype.ext
  change Umap f.symm z.val = z.val
  rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact (congrArg (Umap f).symm h1.symm).trans ((Umap f).symm_apply_apply z.val)

variable {X : g} (hn : IsNilpotent (ad ℂ g X))

/-- The derivative on the enveloping algebra is the commutator with the
image of X. -/
theorem enveloping_arc (u : U) :
    Arc (fun t ↦ Umap (flow hn t) u) u ⁅ι X,u⁆ := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» Y =>
    have h := (flow_arc hn (Arc.const ℂ Y)).map (ι).toLinearMap
    simpa only [zero_add, LieHom.coe_toLinearMap, LieHom.map_lie,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι] using h
  | algebraMap z =>
    simp only [AlgEquiv.commutes, Ring.lie_def, Algebra.commutes, sub_self]
    exact Arc.const ℂ _
  | add u v hu hv =>
    simp only [map_add, lie_add]
    exact hu.add hv
  | mul u v hu hv =>
    simp only [map_mul]
    have h := hu.bilinear hv (LinearMap.mul ℂ U)
    change Arc _ (u*v) (u * ⁅ι X,v⁆ + ⁅ι X,u⁆ * v) at h
    rw [Ring.lie_def, Ring.lie_def] at h
    rw [Ring.lie_def, show ι X * (u * v) - u * v * ι X =
        u * (ι X * v - v * ι X) + (ι X * u - u * ι X) * v by
      simp only [mul_sub, sub_mul, mul_assoc]; abel]
    exact h

theorem enveloping_add (s t : ℂ) (u : U) :
    Umap (flow hn (t+s)) u = Umap (flow hn s) (Umap (flow hn t) u) := by
  have e : flow hn (t+s) = (flow hn t).trans (flow hn s) := by
    ext z
    rw [add_comm, flow_add]
    rfl
  rw [e, ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, AlgEquiv.trans_apply]

/-- Every exponential of a nilpotent inner derivation fixes central elements.
Indeed the polynomial orbit of such an element has zero derivative at every
point. -/
theorem flow_center (r : ℂ) : FixesCenter (flow hn r) := by
  intro z
  apply Subtype.ext
  change Umap (flow hn r) z.val = z.val
  have h := enveloping_arc hn z.val
  rw [Ring.lie_def, Subalgebra.mem_center_iff.mp z.property (ι X), sub_self] at h
  let c (t : ℂ) := Umap (flow hn t) z.val
  have he (s : ℂ) : Arc (fun t ↦ c (t+s)) (c s) 0 := by
    simp only [c, enveloping_add]
    have h' := h.map (Umap (flow hn s)).toLinearMap
    rw [map_zero] at h'
    exact h'
  have h0 : flow hn 0 = LieEquiv.refl := by ext; exact flow_zero hn _
  refine (Arc.constant he r).trans ?_
  dsimp only [c]
  rw [h0, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_refl]
  rfl

end ClassicalFPP.InnerConjugacy
