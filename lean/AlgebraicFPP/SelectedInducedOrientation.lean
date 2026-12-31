import AlgebraicFPP.SelectedPlaneOrientation
import ClassicalFPP.SectionSevenInducedOrientation

/-! Parity on the inducing fibres of the selected tempered summand. -/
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

open CategoryTheory Representations

variable {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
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

include hk hχ hT in
/-- On the selected summand the two irreducible parts are distinguished by
the orientation of the inducing vectors over the positive determinant group. -/
theorem induced_orientation_selected [FiniteDimensional ℝ E]
    (hσ : ∀ a, Continuous (σ a : V → V)) (hs : X.LocallyFiniteSum)
    {μ : Representation ℂ K U} (L : Orientation (χ.comp k) μ)
    (hm : finrank ℂ (μ.IntertwiningMap (KX)) = 1)
    {r : K} (R : Reflection (χ.comp k) r)
    (a : P) (hneg : χ (p a) = -1)
    (b : Representation.Equiv (KX) (F).toRepresentation)
    (d : g →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (hb : ∀ Y v, b (X.action Y v) =
      smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ (d Y) (b v)) :
    ∃ (Y : Representations.{0} Q) (i : Y ⟶ X) (q : X ⟶ Y)
        (S : Orientation (χ.comp k) ((pointRepresentation Y.coaction).comp κ)),
      Y.IsIrreducible ∧ i ≫ q = 𝟙 Y ∧
      (∀ f : μ.IntertwiningMap (KX), ∀ u, linearMap i (linearMap q (f u)) = f u) ∧
      (∀ v, linearMap q (((Ω).transport b).op v) = S.op (linearMap q v)) ∧
      S.Splits Y.action ∧
      ∀ (ε : ℂ) v, v ∈ (S.part ε).toSubmodule ↔
        ∀ z : χ.ker, (b (linearMap i v)).val.val z ∈ T.op.eigenspace ε := by
  have e (v) : b (((Ω).transport b).op v) = (Ω).op (b v) :=
    b.toLinearEquiv.apply_symm_apply ((Ω).op (b v))
  have comm (Y v) : ((Ω).transport b).op (X.action Y v) =
      X.action Y (((Ω).transport b).op v) := by
    apply b.toLinearEquiv.injective
    change b _ = b _
    rw [e,hb,hb,e]
    exact Orientation.commutes p k σ hχ T hT hσ (d Y) (b v)
  obtain ⟨Y,i,q,S,hy,hi,hfix,hS,hor,hsp⟩ :=
    lemma75_selected κ hk X hs R L hm ((Ω).transport b) comm
  refine ⟨Y,i,q,S,hy,hi,hfix,hor,hsp,?_⟩
  have hinj : Function.Injective (linearMap i) :=
    Function.LeftInverse.injective (g := linearMap q)
      (fun v ↦ LinearMap.congr_fun (congrArg linearMap hi) v)
  intro ε v
  rw [← Orientation.onSections_iff p σ T a hneg]
  change v ∈ S.op.eigenspace ε ↔
    (b (linearMap i v)).val ∈ (Orientation.onSections p σ T).op.eigenspace ε
  rw [End.mem_eigenspace_iff,End.mem_eigenspace_iff,← hinj.eq_iff,hS,map_smul]
  rw [← b.toLinearEquiv.injective.eq_iff]
  change b _ = b _ ↔ _
  rw [e,map_smul]
  exact Subtype.ext_iff

#print axioms induced_orientation_selected
end ClassicalFPP.SectionSeven
