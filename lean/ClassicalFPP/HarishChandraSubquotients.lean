import ClassicalFPP.PairSubquotients
import ClassicalFPP.CompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingNoetherian
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u

/-- An algebraic group is linearly reductive if surjections between its
finite-dimensional rational representations admit rational sections. -/
def IsLinearlyReductive (A : Type*) [CommRing A] [Bialgebra ℂ A] : Prop :=
  ∀ (V W : Type u) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W] [FiniteDimensional ℂ V]
    (q : TauCeti.Comodule.Hom ℂ A V W), Function.Surjective q →
      ∃ s : TauCeti.Comodule.Hom ℂ A W V, ∀ w, q (s w) = w

variable {A U : Type*} {V W : Type u} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- Postcomposition as a linear map of rational multiplicity spaces. -/
def postcompose (q : Hom V W) : Hom U V →ₗ[ℂ] Hom U W where
  toFun f := q.comp f
  map_add' f g := TauCeti.Comodule.Hom.comp_add q f g
  map_smul' c f := TauCeti.Comodule.Hom.comp_smul c q f

theorem postcompose_injective (q : Hom V W) (hq : Function.Injective q) :
    Function.Injective (postcompose (U := U) q) := by
  intro f g h
  exact TauCeti.Comodule.Hom.ext fun u ↦ hq (DFunLike.congr_fun h u)

theorem postcompose_surjective [FiniteDimensional ℂ U] (hA : IsLinearlyReductive.{u} A)
    (q : Hom V W) (hq : Function.Surjective q) :
    Function.Surjective (postcompose (U := U) q) := by
  apply postcomp_surjective_of_finite_splittings q hq
  intro S hS
  let p := q.comp S.subtype
  let p' := p.codRestrict p.range p.mem_range_self
  let _ : Module.Finite ℂ S := hS
  have hp' : Function.Surjective p' := by
    intro x
    obtain ⟨v, hv⟩ := TauCeti.Comodule.Hom.mem_range.mp x.property
    exact ⟨v, Subtype.ext hv⟩
  obtain ⟨s, hs⟩ := hA _ _ p' hp'
  exact ⟨s, fun x ↦ congrArg Subtype.val (hs x)⟩

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ g

abbrev envelopingModule (X : PairModule P) : Module U X.V :=
  Module.compHom X.V (UniversalEnvelopingAlgebra.lift ℂ X.action).toRingHom

private theorem envelopingTower (X : PairModule P) :
    letI := X.envelopingModule
    IsScalarTower ℂ U X.V := by
  let _ := X.envelopingModule
  constructor
  intro r u v
  change (UniversalEnvelopingAlgebra.lift ℂ X.action) (r • u) v =
    r • (UniversalEnvelopingAlgebra.lift ℂ X.action) u v
  rw [map_smul]
  rfl

/-- A morphism of pair modules commutes with the enveloping-algebra action. -/
def envelopingLinearMap {X Y : PairModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    letI := X.envelopingModule
    letI := Y.envelopingModule
    X.V →ₗ[U] Y.V := by
  letI := X.envelopingModule
  letI := Y.envelopingModule
  letI := X.envelopingTower
  letI := Y.envelopingTower
  refine { toFun := f, map_add' := map_add f, map_smul' := ?_ }
  apply TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul f
  intro x v
  change f ((UniversalEnvelopingAlgebra.lift ℂ X.action) (UniversalEnvelopingAlgebra.ι ℂ x) v) =
    (UniversalEnvelopingAlgebra.lift ℂ Y.action) (UniversalEnvelopingAlgebra.ι ℂ x) (f v)
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact hf.1 x v


namespace StableSubmodule

variable {X : PairModule P} (S : X.StableSubmodule)

theorem exact_inclusion_projection : Function.Exact S.inclusion S.projection := by
  let _ := X.coaction
  intro v
  change S.carrier.carrier.mkQ v = 0 ↔ ∃ w : ↥S.carrier, (w : X.V) = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

end StableSubmodule

theorem exact_kernel {X Y : PairModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact (stableKernel hf).inclusion f := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change f v = 0 ↔ ∃ w : ↥(stableKernel hf).carrier, (w : X.V) = v
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

theorem exact_cokernel {X Y : PairModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact f (stableImage hf).projection := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change (stableImage hf).carrier.carrier.mkQ v = 0 ↔ ∃ w, f w = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact TauCeti.Comodule.Hom.mem_range

end ClassicalFPP.PairModule

namespace ClassicalFPP.HCModule

universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

private def ofPairModule (Y : PairModule.{u} P.algebraicPair)
    (ha : HasFiniteMultiplicities Y.coaction)
    (hf : letI := Y.envelopingModule; Module.Finite U Y.V) : HCModule P Y.V :=
  ⟨Y.coaction, Y.action, ha, hf, Y.differential, Y.covariance⟩

variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (X : HCModule P V)

/-- The algebraic Harish–Chandra structure on a simultaneously stable subspace. -/
def submodule (S : X.toPairModule.StableSubmodule) : HCModule P S.asPairModule.V := by
  refine ofPairModule S.asPairModule ?_ ?_
  · let _ := X.compactAction
    let _ := S.asPairModule.coaction
    intro n τ hτ
    let _ := τ
    let _ := X.admissible n τ hτ
    have _ : IsNoetherian ℂ (TauCeti.Comodule.Hom ℂ A (Fin n → ℂ) X.toPairModule.V) := by
      obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' ℂ
        (TauCeti.Comodule.Hom ℂ A (Fin n → ℂ) X.toPairModule.V)
      exact isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr hf)
    let i := PairModule.toComoduleHom S.inclusion_intertwines
    have hi : Function.Injective i := by
      intro v w h
      exact Subtype.ext h
    exact Module.Finite.of_injective (RationalComodule.postcompose i)
      (RationalComodule.postcompose_injective i hi)
  · let _ := X.toPairModule.envelopingModule
    let _ := S.asPairModule.envelopingModule
    let _ : Module.Finite U X.toPairModule.V := X.finitelyGenerated
    let _ : IsNoetherianRing U :=
      Langlands.RealCoveringGroups.isNoetherianRing_universalEnvelopingAlgebra
    let i := PairModule.envelopingLinearMap S.inclusion_intertwines
    exact Module.Finite.of_injective i (fun v w h ↦ Subtype.ext h)

/-- Kernels of morphisms of Harish–Chandra modules are Harish–Chandra modules. -/
def kernel {Y : HCModule P W} {f : V →ₗ[ℂ] W}
    (hf : X.toPairModule.Intertwines Y.toPairModule f) :
    HCModule P (PairModule.stableKernel hf).asPairModule.V :=
  X.submodule (PairModule.stableKernel hf)

/-- Images of morphisms of Harish–Chandra modules are Harish–Chandra modules. -/
def image {Y : HCModule P W} {f : V →ₗ[ℂ] W}
    (hf : X.toPairModule.Intertwines Y.toPairModule f) :
    HCModule P (PairModule.stableImage hf).asPairModule.V :=
  Y.submodule (PairModule.stableImage hf)

/-- Quotients retain admissibility for a linearly reductive compact group
and retain finite generation by surjectivity of the projection. -/
def quotient (S : X.toPairModule.StableSubmodule)
    (hK : RationalComodule.IsLinearlyReductive.{u} A) : HCModule P S.quotientPairModule.V := by
  refine ofPairModule S.quotientPairModule ?_ ?_
  · let _ := X.compactAction
    let _ := S.quotientPairModule.coaction
    intro n τ hτ
    let _ := τ
    let _ := X.admissible n τ hτ
    let q := PairModule.toComoduleHom S.projection_intertwines
    have hq : Function.Surjective q := by
      let _ := X.toPairModule.coaction
      exact S.carrier.carrier.mkQ_surjective
    exact Module.Finite.of_surjective (RationalComodule.postcompose q)
      (RationalComodule.postcompose_surjective hK q hq)
  · let _ := X.toPairModule.envelopingModule
    let _ := S.quotientPairModule.envelopingModule
    let _ : Module.Finite U X.toPairModule.V := X.finitelyGenerated
    let q := PairModule.envelopingLinearMap S.projection_intertwines
    have hq : Function.Surjective q := by
      let _ := X.toPairModule.coaction
      exact S.carrier.carrier.mkQ_surjective
    exact Module.Finite.of_surjective q hq


/-- The cokernel of a morphism is an algebraic Harish–Chandra module for
a linearly reductive compact group. -/
def cokernel {Y : HCModule P W} {f : V →ₗ[ℂ] W}
    (hf : X.toPairModule.Intertwines Y.toPairModule f)
    (hK : RationalComodule.IsLinearlyReductive.{u} A) :
    HCModule P (PairModule.stableImage hf).quotientPairModule.V :=
  Y.quotient (PairModule.stableImage hf) hK

end ClassicalFPP.HCModule
