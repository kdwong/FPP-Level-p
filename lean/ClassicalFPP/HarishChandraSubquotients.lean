import ClassicalFPP.PairSubquotients
import ClassicalFPP.CompactMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Noetherian
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.GKModule

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ g

abbrev envelopingModule (X : GKModule P) : Module U X.V :=
  Module.compHom X.V (UniversalEnvelopingAlgebra.lift ℂ X.action).toRingHom

private theorem envelopingTower (X : GKModule P) :
    letI := X.envelopingModule
    IsScalarTower ℂ U X.V := by
  let _ := X.envelopingModule
  constructor
  intro r u v
  change (UniversalEnvelopingAlgebra.lift ℂ X.action) (r • u) v =
    r • (UniversalEnvelopingAlgebra.lift ℂ X.action) u v
  rw [map_smul]
  rfl

/-- A morphism of joint modules commutes with the enveloping-algebra action. -/
def envelopingLinearMap {X Y : GKModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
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

variable {X : GKModule P} (S : X.StableSubmodule)

theorem exact_inclusion_projection : Function.Exact S.inclusion S.projection := by
  let _ := X.coaction
  intro v
  change S.carrier.carrier.mkQ v = 0 ↔ ∃ w : ↥S.carrier, (w : X.V) = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

end StableSubmodule

theorem exact_kernel {X Y : GKModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact (stableKernel hf).inclusion f := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change f v = 0 ↔ ∃ w : ↥(stableKernel hf).carrier, (w : X.V) = v
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

theorem exact_cokernel {X Y : GKModule P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact f (stableImage hf).projection := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change (stableImage hf).carrier.carrier.mkQ v = 0 ↔ ∃ w, f w = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact TauCeti.Comodule.Hom.mem_range

end ClassicalFPP.GKModule

namespace ClassicalFPP.HarishChandraAction

universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

private def ofGKModule (Y : GKModule.{u} P.pairCoordinates)
    (ha : HasFiniteMultiplicities Y.coaction)
    (hf : letI := Y.envelopingModule; Module.Finite U Y.V) : HarishChandraAction P Y.V :=
  ⟨Y.coaction, Y.action, Y.isHarishChandra_iff.mpr ⟨hf, ha⟩⟩

variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (X : HarishChandraAction P V)

/-- The algebraic Harish–Chandra structure on a simultaneously stable subspace. -/
def submodule (S : X.toGKModule.StableSubmodule) : HarishChandraAction P S.asGKModule.V := by
  refine ofGKModule S.asGKModule ?_ ?_
  · let _ := X.compactAction
    let _ := S.asGKModule.coaction
    intro n τ hτ
    let _ := τ
    let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ A (Fin n → ℂ) X.toGKModule.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    let _ : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A (Fin n → ℂ) X.toGKModule.V) :=
      X.admissible n τ hτ
    let i := GKModule.toComoduleHom S.inclusion_intertwines
    have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext h
    exact Module.Finite.of_injective (RationalComodule.postcompose i)
      (RationalComodule.postcompose_injective i hi)
  · let _ := X.toGKModule.envelopingModule
    let _ := S.asGKModule.envelopingModule
    let _ : Module.Finite U X.toGKModule.V := X.finitelyGenerated
    let _ : IsNoetherianRing U :=
      Langlands.HarishChandra.enveloping_noetherian 𝔤
    let i := GKModule.envelopingLinearMap S.inclusion_intertwines
    exact Module.Finite.of_injective i (fun v w h ↦ Subtype.ext h)

/-- Kernels of morphisms of Harish–Chandra modules are Harish–Chandra modules. -/
def kernel {Y : HarishChandraAction P W} {f : V →ₗ[ℂ] W}
    (hf : X.toGKModule.Intertwines Y.toGKModule f) :
    HarishChandraAction P (GKModule.stableKernel hf).asGKModule.V :=
  X.submodule (GKModule.stableKernel hf)

/-- Images of morphisms of Harish–Chandra modules are Harish–Chandra modules. -/
def image {Y : HarishChandraAction P W} {f : V →ₗ[ℂ] W}
    (hf : X.toGKModule.Intertwines Y.toGKModule f) :
    HarishChandraAction P (GKModule.stableImage hf).asGKModule.V :=
  Y.submodule (GKModule.stableImage hf)

/-- Quotients retain admissibility for a linearly reductive compact group
and retain finite generation by surjectivity of the projection. -/
def quotient (S : X.toGKModule.StableSubmodule)
    (hK : RationalComodule.IsLinearlyReductive.{u} A) : HarishChandraAction P S.quotientGKModule.V := by
  refine ofGKModule S.quotientGKModule ?_ ?_
  · let _ := X.compactAction
    let _ := S.quotientGKModule.coaction
    intro n τ hτ
    let _ := τ
    let _ := X.admissible n τ hτ
    let q := GKModule.toComoduleHom S.projection_intertwines
    have hq : Function.Surjective q := by
      let _ := X.toGKModule.coaction
      exact S.carrier.carrier.mkQ_surjective
    exact Module.Finite.of_surjective (RationalComodule.postcompose q)
      (RationalComodule.postcompose_surjective hK q hq)
  · let _ := X.toGKModule.envelopingModule
    let _ := S.quotientGKModule.envelopingModule
    let _ : Module.Finite U X.toGKModule.V := X.finitelyGenerated
    let q := GKModule.envelopingLinearMap S.projection_intertwines
    have hq : Function.Surjective q := by
      let _ := X.toGKModule.coaction
      exact S.carrier.carrier.mkQ_surjective
    exact Module.Finite.of_surjective q hq


/-- The cokernel of a morphism is an algebraic Harish–Chandra module for
a linearly reductive compact group. -/
def cokernel {Y : HarishChandraAction P W} {f : V →ₗ[ℂ] W}
    (hf : X.toGKModule.Intertwines Y.toGKModule f)
    (hK : RationalComodule.IsLinearlyReductive.{u} A) :
    HarishChandraAction P (GKModule.stableImage hf).quotientGKModule.V :=
  Y.quotient (GKModule.stableImage hf) hK

end ClassicalFPP.HarishChandraAction
