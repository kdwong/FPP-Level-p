import AlgebraicFPP.AngularOperatorPassage

/-! Adjacent parabolics specified by generators of their action graphs. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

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

/-- The compact equivariance condition and the differential equations
specified by the graph of an infinitesimal action. -/
def GraphEquations (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (S : Set (g × End ℂ W)) : Condition P W :=
  fun X e ↦ Compact P r d X e ∧ Operators P W S X e

/-- The two additional equations in the direction of a simple root. -/
def adjoinRoot (C : Set (g × End ℂ W)) (H E : g) (s : ℂ) : Set (g × End ℂ W) :=
  insert (H, (s+1) • (LinearMap.id : End ℂ W)) (insert (E,0) C)

theorem graph_iff_side (S C : Set (g × End ℂ W)) (H E : g) (s : ℂ)
    (hs : Submodule.span ℂ S = Submodule.span ℂ (adjoinRoot C H E s))
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) :
    GraphEquations P r d S X e ↔ OperatorSide P r d C H E s X e := by
  unfold GraphEquations
  rw [← operators_span S X e, hs, operators_span]
  constructor
  · rintro ⟨hk,ho⟩
    have hH := ho (H,(s+1) • (LinearMap.id : End ℂ W)) (Set.mem_insert _ _)
    have hE := ho (E,0) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    refine ⟨⟨hk, fun _ h ↦ False.elim h, ?_, hE⟩, ?_⟩
    · intro v
      exact hH v
    · exact fun y hy ↦ ho y (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
  · rintro ⟨⟨hk,_,hH,hE⟩,ho⟩
    refine ⟨hk,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hH
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hE
    exact ho z hz

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {S T U : M → Set (g × End ℂ W)}

/-- For each parameter away from a countable family of affine
hyperplanes the two sets of equations are naturally equivalent. -/
def GenericChanges (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (S T : M → Set (g × End ℂ W)) : Prop :=
  Generic (fun z ↦ Changes (GraphEquations P r d (S z)) (GraphEquations P r d (T z)))

variable {r d}

theorem GenericChanges.refl (S : M → Set (g × End ℂ W)) : GenericChanges P r d S S :=
  Generic.all fun _ ↦ Changes.refl _

theorem GenericChanges.trans (h : GenericChanges P r d S T) (k : GenericChanges P r d T U) :
    GenericChanges P r d S U :=
  (Generic.and h k).mono fun _ h' ↦ h'.1.trans h'.2

/-- Only generators of the two parabolic actions need to be compared.
The common graph includes the action of any retained Levi factors. -/
theorem GenericChanges.adjacent (C : M → Set (g × End ℂ W))
    (H E F : g) (f : Dual ℂ M) (a : ℂ)
    (ht : IsSl2Triple H E F) (hr : PreservesLine P r (angular E F))
    (hc : ∀ z, StableOperators (angular E F) (C z)) (hf : f ≠ 0)
    (D : Set ℂ) (hd : D.Countable)
    (hw : ∀ X : Representations.{0} P, Weights (X.action (angular E F)) D)
    (hS : ∀ z, Submodule.span ℂ (S z) =
      Submodule.span ℂ (adjoinRoot (C z) H E (f z + a)))
    (hT : ∀ z, Submodule.span ℂ (T z) =
      Submodule.span ℂ (adjoinRoot (C z) (-H) (-F) (-(f z + a)))) :
    GenericChanges P r d S T := by
  apply (generic_operator_change r d C H E F f a ht hr hc hf D hd hw).mono
  intro z hz
  exact (Changes.of_iff (graph_iff_side r d _ _ _ _ _ (hS z))).trans (hz.trans
    (Changes.of_iff fun X e ↦ (graph_iff_side r d _ _ _ _ _ (hT z) X e).symm))

end ClassicalFPP.OrdinaryInduction.Angular
