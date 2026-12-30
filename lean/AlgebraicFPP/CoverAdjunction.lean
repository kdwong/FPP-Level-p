import AlgebraicFPP.CoverDescendingPart

/-! Descent of compact coefficients is right adjoint to pullback. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour CompactFactor TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  (F : AlgebraicCover P Q)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (Y : Representations.{0} Q)

theorem part_hom_bijective (X : Representations.{0} P) :
    Function.Bijective (fun f : X ⟶ (F.part hc Y).obj ↦
      F.pullFunctor.map f ≫ (F.part hc Y).inclusion) := by
  let D := F.part hc Y
  let i := linearMap D.inclusion
  constructor
  · intro a b he
    apply Representations.hom_ext
    apply LinearMap.ext
    intro v
    apply D.injective
    exact LinearMap.congr_fun (congrArg linearMap he) v
  intro f
  have h (v : X.V) : linearMap f v ∈ i.range := by
    change linearMap f v ∈ LinearMap.range (linearMap D.inclusion)
    rw [D.image]
    exact F.image_of_pull Y X f v
  let e := LinearEquiv.ofInjective i D.injective
  let u := e.symm.toLinearMap.comp ((linearMap f).codRestrict i.range h)
  have hu : i.comp u = linearMap f := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (e.apply_symm_apply ⟨linearMap f v,h v⟩)
  have ht : (F.pull X).Intertwines Y (i.comp u) := hu.symm ▸ morphism_intertwines f
  have hv := intertwines_of_injective_comp (morphism_intertwines D.inclusion) D.injective ht
  exact ⟨ofMap u (F.reflects_intertwines X D.obj u hv),Representations.hom_ext hu⟩

def partHom (X : Representations.{0} P) (Y : Representations.{0} Q) :
    (F.pullFunctor.obj X ⟶ Y) ≃ (X ⟶ (F.part hc Y).obj) :=
  (Equiv.ofBijective _ (F.part_hom_bijective hc Y X)).symm

theorem partHom_natural (X' X : Representations.{0} P) (Y : Representations.{0} Q)
    (f : X' ⟶ X) (u : F.pullFunctor.obj X ⟶ Y) :
    F.partHom hc X' Y (F.pullFunctor.map f ≫ u) = f ≫ F.partHom hc X Y u := by
  apply (F.partHom hc X' Y).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = F.pullFunctor.map (f ≫ F.partHom hc X Y u) ≫ (F.part hc Y).inclusion
  rw [Functor.map_comp,Category.assoc]
  exact congrArg (fun a ↦ F.pullFunctor.map f ≫ a)
    ((F.partHom hc X Y).symm_apply_apply u).symm

/-- Projection onto representations descending to the quotient pair. -/
def projection (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1) :
    Representations.{0} Q ⥤ Representations.{0} P :=
  Adjunction.rightAdjointOfEquiv (F := F.pullFunctor) (G_obj := fun Y ↦ (F.part hc Y).obj)
    (F.partHom hc) (F.partHom_natural hc)

def adjunction : F.pullFunctor ⊣ F.projection hc :=
  Adjunction.adjunctionOfEquivRight (F := F.pullFunctor) (G_obj := fun Y ↦ (F.part hc Y).obj)
    (F.partHom hc) (F.partHom_natural hc)

theorem counit_eq : (F.adjunction hc).counit.app Y = (F.part hc Y).inclusion := by
  change F.pullFunctor.map (𝟙 (F.part hc Y).obj) ≫ (F.part hc Y).inclusion = _
  rw [F.pullFunctor.map_id,Category.id_comp]

theorem counit_injective :
    Function.Injective (linearMap ((F.adjunction hc).counit.app Y)) := by
  rw [F.counit_eq hc Y]
  exact (F.part hc Y).injective

end AlgebraicCover

end ClassicalFPP
