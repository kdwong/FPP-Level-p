import ClassicalFPP.SectionSevenAlgebraicOrientation
import ClassicalFPP.SectionSevenSmoothParity

/-! The orientation summands of tempered induction. -/

noncomputable section
open Module Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Manifold ContDiff TensorProduct Topology Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1050000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K U W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ K U} {τ : Representation ℂ K W}
    {ψ : K →* ℤˣ}

def Orientation.transport (T : Orientation ψ τ) (e : ρ.Equiv τ) : Orientation ψ ρ where
  op := e.toLinearEquiv.symm.toLinearMap.comp (T.op.comp e.toLinearEquiv.toLinearMap)
  square := by
    apply LinearMap.ext
    intro v
    let b := e.toLinearEquiv
    change b.symm (T.op (b (b.symm (T.op (b v))))) = v
    rw [b.apply_symm_apply, ← End.mul_apply, T.square, End.one_apply, b.symm_apply_apply]
  twist k v := by
    let b := e.toLinearEquiv
    have h (u) : b (ρ k u) = τ k (b u) := e.toIntertwiningMap.isIntertwining _ _ k u
    change b.symm (T.op (b (ρ k v))) = signValue (ψ k) • ρ k (b.symm (T.op (b v)))
    apply b.injective
    rw [b.apply_symm_apply, map_smul, h, h, b.apply_symm_apply, T.twist]

theorem Orientation.transport_op (T : Orientation ψ τ) (e : ρ.Equiv τ) (u) :
    e ((T.transport e).op u) = T.op (e u) := e.toLinearEquiv.apply_symm_apply _

variable {P G E H V : Type} [Group P] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
  {χ : G →* ℤˣ} (hχ : ∀ x, ∀ᶠ y in 𝓝 x, χ y = χ x)
  (T : Orientation (χ.comp p) σ) (hT : Continuous T.op)
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {Q : GKCoordinates (ℂ ⊗[ℝ] A) g} [Q.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
  (X : Representations.{0} Q)

local notation "KX" => ((pointRepresentation X.coaction).comp κ)
local notation "F" => smoothCompactFiniteSections (IG := I) p k σ
local notation "Ω" => Orientation.smooth (I := I) p k σ T hχ hT

include hk in
/-- Vogan's irreducibility on the full general linear group is
the hypothesis hi. No irreducibility, inequivalence or nonvanishing
is required of either restriction. The same proof works for the
product determinant character. -/
theorem induced_orientation [FiniteDimensional ℝ E] (hσ : ∀ a, Continuous (σ a : V → V))
    (hi : X.IsIrreducible) (ha : X.IsHarishChandra)
    {r : K} (R : Reflection (χ.comp k) r)
    (a : P) (hneg : χ (p a) = -1)
    (b : Representation.Equiv (KX) (F).toRepresentation)
    (d : g →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (hb : ∀ Y v, b (X.action Y v) =
      smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ (d Y) (b v)) :
    ((Ω).transport b).Splits X.action ∧
    ∀ (ε : ℂ) v, v ∈ (((Ω).transport b).part ε).toSubmodule ↔
      ∀ z : χ.ker, (b v).val.val z ∈ T.op.eigenspace ε := by
  have e (v) : b (((Ω).transport b).op v) = (Ω).op (b v) :=
    b.toLinearEquiv.apply_symm_apply ((Ω).op (b v))
  constructor
  · apply lemma75 κ hk X hi ha R
    intro Y v
    apply b.toLinearEquiv.injective
    change b _ = b _
    rw [e, hb, hb, e]
    exact Orientation.commutes p k σ hχ T hT hσ (d Y) (b v)
  intro ε v
  rw [← Orientation.onSections_iff p σ T a hneg]
  change v ∈ ((Ω).transport b).op.eigenspace ε ↔
    (b v).val ∈ (Orientation.onSections p σ T).op.eigenspace ε
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff]
  rw [← b.toLinearEquiv.injective.eq_iff]
  change b _ = b _ ↔ _
  rw [e, map_smul]
  exact Subtype.ext_iff

end ClassicalFPP.SectionSeven
