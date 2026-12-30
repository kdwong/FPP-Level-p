import AlgebraicFPP.SpherePassage

/-! Comparison by generators of the infinitesimal parabolic actions. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

open Module
open scoped TensorProduct

variable {ι : Type} [Fintype ι]



open PlaneActions
local notation "dimK" => (Fintype.card ι : ℂ)

/-- The equation along the longitudinal axis has the shift $bd/2$
where $b=\pm1$ is the choice of positive system and $d$ is the
multiplicity of the restricted root. -/
def adjoin (C : Set (g × End ℂ W)) (F : OrthogonalFrame ι g)
    (R : ι → ι → End ℂ W) (t b : ℂ) : Set (g × End ℂ W) :=
  {z | z ∈ C ∨
    z = (F.X none, ((t+b*dimK)/2) • (LinearMap.id : End ℂ W)) ∨
    (∃ i, z = (F.X (some i) - b • F.J none (some i), 0)) ∨
    ∃ i j, z = (F.J (some i) (some j), R i j)}

theorem graph_iff (S C : Set (g × End ℂ W)) (F : OrthogonalFrame ι g)
    (R : ι → ι → End ℂ W) (t b : ℂ)
    (hs : Submodule.span ℂ S = Submodule.span ℂ (adjoin C F R t b))
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) :
    GraphEquations P r d S X e ↔ Side P r d C F R t b X e := by
  unfold GraphEquations
  rw [← operators_span S X e, hs, operators_span]
  have he (i : ι) (v : X.V) :
      e (X.action (F.X (some i) - b • F.J none (some i)) v) = 0 ↔
        e ((F.map X.action).actions.Y i v) = b • e ((F.map X.action).actions.A i v) := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      sub_eq_zero]
    rfl
  constructor
  · rintro ⟨hk,ho⟩
    refine ⟨hk, fun z hz ↦ ho z (Or.inl hz), ?_, ?_, ?_⟩
    · exact fun i j ↦ ho _ (Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩)))
    · exact ho _ (Or.inr (Or.inl rfl))
    · exact fun i v ↦ (he i v).mp (ho _ (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))) v)
  · rintro ⟨hk,ho,hm,hh,hy⟩
    refine ⟨hk,?_⟩
    intro z hz
    rcases hz with hz | rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · exact ho z hz
    · exact hh
    · exact fun v ↦ (he i v).mpr (hy i v)
    · exact hm i j

end ClassicalFPP.OrdinaryInduction.Angular.Sphere

namespace ClassicalFPP.OrdinaryInduction.Angular
open Sphere Module

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3400
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {r : A →ₐ[ℂ] B} {d : TauCeti.Comodule ℂ B W}
  {M : Type} [AddCommGroup M] [Module ℂ M] {ι : Type} [Fintype ι]
  {S T : M → Set (g × End ℂ W)}

/-- The generic comparison for a restricted root of orthogonal type
with trivial or spin inducing coefficient. -/
theorem GenericChanges.sphere (C : M → Set (g × End ℂ W))
    (F : OrthogonalFrame ι g) (R : ι → ι → End ℂ W)
    (a : ℂ) (hb : PlaneActions.FibreRelations R a)
    (f : Dual ℂ M) (u : ℂ) (hf : f ≠ 0)
    (hr : PreservesRotations P r F) (hc : ∀ z i j, StableOperators (F.J i j) (C z))
    (D : Set ℂ) (hd : D.Countable)
    (hw : ∀ X : Representations.{0} P, Weights (F.map X.action).actions.omega D)
    (hS : ∀ z, Submodule.span ℂ (S z) =
      Submodule.span ℂ (Sphere.adjoin (C z) F R (f z + u) 1))
    (hT : ∀ z, Submodule.span ℂ (T z) =
      Submodule.span ℂ (Sphere.adjoin (C z) F R (f z + u) (-1))) :
    GenericChanges P r d S T := by
  let k := offset (Fintype.card ι : ℂ) a
  apply (generic_angular f hf u (spectralRoot k '' D) (hd.image _)).mono
  intro z hz
  have he := change_side r d (C z) F R hb hr (hc z) hw hz
  exact (Changes.of_iff (Sphere.graph_iff r d _ _ _ _ _ _ (hS z))).trans
    (he.trans (Changes.of_iff fun X e ↦ (Sphere.graph_iff r d _ _ _ _ _ _ (hT z) X e).symm))

end ClassicalFPP.OrdinaryInduction.Angular
