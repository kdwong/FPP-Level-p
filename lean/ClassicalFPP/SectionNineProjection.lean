import SharedGK.Subquotients.JointIsotypic
import ClassicalFPP.SectionNineBranching

/-! The tensor occurrences of an extended module on restriction.
The lowest types of the identity component separate the vectors of
the restricted lowest type. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

open RationalComodule
variable {G K U V W Y : Type} [Group G] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {π : Representation ℂ G U} {ρ : Representation ℂ G V}
  {σ : Representation ℂ G W} {ι : K →* G}

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  (D : CompactWeightData P) (X : HC.{0} R.pair)

def LowestRestriction (ν : Representation ℂ R.K V) : Prop :=
  ∀ v : V, v ≠ 0 → ∃ δ : CompactType A₀, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧
    ∃ a : ν.IntertwiningMap (R.action δ.action), a v ≠ 0

variable {R D X}

theorem lowest_tensor_projection {ι : R.K →* G}
    (h : LowestRestriction R D X (ρ.comp ι))
    (e : Representation.Equiv (σ.comp ι) (isotropyRepresentation R D))
    (f : π.IntertwiningMap (ρ.tprod σ)) (hf : Function.Injective f)
    (θ : CompactType A₀) (g : Representation.IntertwiningMap (R.action θ.action) (π.comp ι))
    (hg : g.toLinearMap ≠ 0) :
    ∃ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧ Neighbor R D δ θ := by
  have hex : ∃ u, g u ≠ 0 := by
    by_contra! h₀
    exact hg (LinearMap.ext h₀)
  obtain ⟨u,hu⟩ := hex
  have hne : f (g u) ≠ 0 := fun eq ↦ hu (hf (eq.trans f.map_zero.symm))
  obtain ⟨d,hd⟩ : ∃ d : Module.Dual ℂ W, LinearMap.tensorComponent d (f (g u)) ≠ 0 := by
    by_contra! h₀
    exact hne (CompactHecke.tensor_eq_of_components fun d ↦ by rw [h₀,map_zero])
  obtain ⟨δ,hδ,a,ha⟩ := h _ hd
  let ν : Representation ℂ R.K V := ρ.comp ι
  let ω : Representation ℂ R.K W := σ.comp ι
  let F : Representation.IntertwiningMap (π.comp ι) (ν.tprod ω) :=
    ⟨f.toLinearMap,fun k ↦ f.isIntertwining' (ι k)⟩
  let b := (a.tensor e.toIntertwiningMap).comp (F.comp g)
  refine ⟨δ,hδ,b,fun hb ↦ ha ?_⟩
  have he : TensorProduct.map a.toLinearMap e.toLinearEquiv.toLinearMap (f (g u)) = 0 :=
    LinearMap.congr_fun hb u
  have h₁ := congrArg (LinearMap.tensorComponent (d.comp e.symm.toLinearEquiv.toLinearMap)) he
  have h₂ : (d.comp e.symm.toLinearEquiv.toLinearMap).comp e.toLinearEquiv.toLinearMap = d :=
    LinearMap.ext fun w ↦ congrArg d (e.toLinearEquiv.symm_apply_apply w)
  rw [LinearMap.tensorComponent_map,h₂,map_zero] at h₁
  exact h₁

theorem compact_irreducible {B l : Type} [CommRing B] [HopfAlgebra ℝ B]
    [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] B) l}
    (L : S.Presentation) (τ : CompactType B) :
    Representation.IsIrreducible (L.action τ.action) := by
  rw [L.action_eq_points]
  apply restriction_irreducible _ _ _ τ.simple
  intro x y he
  apply L.separates
  intro p
  obtain ⟨k,rfl⟩ := L.point_surjective p
  exact he k

end ClassicalFPP.SectionNine
