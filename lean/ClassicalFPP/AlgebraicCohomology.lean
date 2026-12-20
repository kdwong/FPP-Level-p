import ClassicalFPP.HarishChandra
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Algebraic pair modules need neither admissibility nor finite generation.
Injective resolutions for cohomological induction are taken in this larger
class of modules. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The Lie inclusion and adjoint coaction defining the compatibility
conditions on modules for an algebraic pair. -/
structure AlgebraicPair (A g : Type*) [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] where
  inclusion : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ g
  adjoint : TauCeti.Comodule ℂ A g

/-- A module for an algebraic pair, with no finiteness conditions. -/
structure PairModule {A g : Type*} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] (P : AlgebraicPair A g) where
  V : ModuleCat.{u} ℂ
  action : g →ₗ⁅ℂ⁆ Module.End ℂ V
  coaction : TauCeti.Comodule ℂ A V
  differential :
    letI := coaction
    ∀ D, action (P.inclusion D) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D)
  covariance :
    letI := P.adjoint
    letI := coaction
    letI := TauCeti.Comodule.tensor ℂ A g V
    ∃ f : TauCeti.Comodule.Hom ℂ A (g ⊗[ℂ] V) V,
      f.toLinearMap = TensorProduct.lift action.toLinearMap

namespace PairModule

variable {A B g h : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : AlgebraicPair A g} {Q : AlgebraicPair B h}

abbrev coact (X : PairModule.{u} P) : X.V →ₗ[ℂ] X.V ⊗[ℂ] A := X.coaction.coact

/-- A linear map from the restriction of `X` to `Y` intertwines the Lie
action pulled back by `j` and the coaction corestricted by `r`. -/
def IntertwinesRestriction (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    (X : PairModule.{u} P) (Y : PairModule.{u} Q) (f : X.V →ₗ[ℂ] Y.V) : Prop :=
  (∀ Z v, f (X.action (j Z) v) = Y.action Z (f v)) ∧
    Y.coact.comp f = (TensorProduct.map f r).comp X.coact

abbrev Intertwines (X Y : PairModule.{u} P) (f : X.V →ₗ[ℂ] Y.V) : Prop :=
  IntertwinesRestriction LieHom.id LinearMap.id X Y f

/-- Injectivity in the category of all modules for the pair. -/
def IsInjective (I : PairModule.{u} P) : Prop :=
  ∀ (X Y : PairModule.{u} P) (i : X.V →ₗ[ℂ] Y.V) (f : X.V →ₗ[ℂ] I.V),
    X.Intertwines Y i → Function.Injective i → X.Intertwines I f →
    ∃ F : Y.V →ₗ[ℂ] I.V, Y.Intertwines I F ∧ F.comp i = f

/-- A cochain complex of modules for one pair, indexed in nonnegative degree. -/
structure Cochain (P : AlgebraicPair A g) where
  term : ℕ → PairModule.{u} P
  d : ∀ n, (term n).V →ₗ[ℂ] (term (n + 1)).V
  intertwines : ∀ n, (term n).Intertwines (term (n + 1)) (d n)
  square_zero : ∀ n, (d (n + 1)).comp (d n) = 0

/-- An injective resolution is an exact augmented cochain complex with
injective terms. Exactness is taken on the underlying complex vector spaces. -/
structure InjectiveResolution (X : PairModule.{u} P) extends Cochain.{u} P where
  augmentation : X.V →ₗ[ℂ] (term 0).V
  augmentation_intertwines : X.Intertwines (term 0) augmentation
  augmentation_injective : Function.Injective augmentation
  exact_zero : LinearMap.range augmentation = LinearMap.ker (d 0)
  exact_succ : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))
  injective : ∀ n, (term n).IsInjective

namespace Cochain

variable (J : Cochain.{u} P)

def boundaries : (n : ℕ) → Submodule ℂ (J.term n).V
  | 0 => ⊥
  | n + 1 => LinearMap.range (J.d n)

/-- `X` realizes the cohomology in degree `n` if it is the quotient of the
cycles by the boundaries, with the induced Lie action and coaction. -/
def IsCohomology (n : ℕ) (X : PairModule.{u} P) : Prop :=
  ∃ (Z : PairModule.{u} P) (i : Z.V →ₗ[ℂ] (J.term n).V) (p : Z.V →ₗ[ℂ] X.V),
    Z.Intertwines (J.term n) i ∧ Z.Intertwines X p ∧
    Function.Injective i ∧ LinearMap.range i = LinearMap.ker (J.d n) ∧
    Function.Surjective p ∧ LinearMap.ker p = (J.boundaries n).comap i

end Cochain

/-- Algebraic parabolic coinduction is the right adjoint to restriction
from the ambient Lie algebra to the parabolic with the compact group fixed.
The counit is evaluation at the unit of the enveloping algebra. -/
def IsCoinduced {Q : AlgebraicPair A h} (j : h →ₗ⁅ℂ⁆ g)
    (Z : PairModule.{u} Q) (M : PairModule.{u} P) : Prop :=
  ∃ e : M.V →ₗ[ℂ] Z.V,
    IntertwinesRestriction j LinearMap.id M Z e ∧
    ∀ (Y : PairModule.{u} P) (f : Y.V →ₗ[ℂ] Z.V),
      IntertwinesRestriction j LinearMap.id Y Z f →
      ∃! F : Y.V →ₗ[ℂ] M.V, Y.Intertwines M F ∧ e.comp F = f

/-- The algebraic Zuckerman functor is the right adjoint to restricting the
compact group at fixed ambient Lie algebra. -/
def IsZuckerman {Q : AlgebraicPair B g} (r : A →ₗ[ℂ] B)
    (M : PairModule.{u} Q) (N : PairModule.{u} P) (e : N.V →ₗ[ℂ] M.V) : Prop :=
  IntertwinesRestriction LieHom.id r N M e ∧
  ∀ (Y : PairModule.{u} P) (f : Y.V →ₗ[ℂ] M.V),
    IntertwinesRestriction LieHom.id r Y M f →
    ∃! F : Y.V →ₗ[ℂ] N.V, Y.Intertwines N F ∧ e.comp F = f

/-- The relational definition of the right-derived Zuckerman functor.
The complex `J` is obtained by applying the adjunction termwise to an
injective resolution, with the induced differentials. -/
def IsDerivedZuckerman {Q : AlgebraicPair B g} (r : A →ₗ[ℂ] B) (n : ℕ)
    (M : PairModule.{u} Q) (X : PairModule.{u} P) : Prop :=
  ∃ (I : InjectiveResolution.{u} M) (J : Cochain.{u} P)
    (e : ∀ j, (J.term j).V →ₗ[ℂ] (I.term j).V),
    (∀ j, IsZuckerman r (I.term j) (J.term j) (e j)) ∧
    (∀ j, (e (j + 1)).comp (J.d j) = (I.d j).comp (e j)) ∧
    J.IsCohomology n X

end PairModule

section HarishChandra

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {W : Type u} [AddCommGroup W] [Module ℂ W]

abbrev CartanPair.algebraicPair (P : CartanPair A₀ g₀) :
    AlgebraicPair (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀) := ⟨P.inclusion, P.adjoint⟩

abbrev HCModule.toPairModule {P : CartanPair A₀ g₀} (X : HCModule P W) :
    PairModule.{u} P.algebraicPair where
  V := ModuleCat.of ℂ W
  action := X.lieAction
  coaction := X.compactAction
  differential := X.agreesOnLieK
  covariance := X.adjointCompatible

end HarishChandra
end ClassicalFPP
