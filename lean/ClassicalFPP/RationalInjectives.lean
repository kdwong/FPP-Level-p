import ClassicalFPP.RationalAdjunction
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.ZuckermanComplex
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A : Type a} {𝔤 : Type g} [CommRing A] [Bialgebra ℂ A]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {P : PairCoordinates A 𝔤}

local notation "𝔟" => (⊥ : LieSubalgebra ℂ 𝔤)
local notation "ε" => (Coalgebra.counit (R := ℂ) (A := A))

private def trivialPair : PairCoordinates ℂ 𝔟 where
  inclusion := 0
  adjoint := TauCeti.Comodule.trivial (R := ℂ) (C := ℂ) (M := 𝔟)

private def linearObject (V : ModuleCat.{v} ℂ) : GKModule.{v}
    (trivialPair (𝔤 := 𝔤)) where
  V := V
  action := 0
  coaction := TauCeti.Comodule.trivial (R := ℂ) (C := ℂ) (M := V)
  compatible := by
    refine (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · let _ := TauCeti.Comodule.trivial (R := ℂ) (C := ℂ) (M := V)
      intro D
      apply LinearMap.ext
      intro u
      rw [TauCeti.Comodule.coactComponent_apply, TauCeti.Comodule.trivial_coact_apply,
        LinearMap.tensorComponent_tmul]
      simp [tangentFunctional]
    · let _ := (trivialPair (𝔤 := 𝔤)).adjoint
      let _ := TauCeti.Comodule.trivial (R := ℂ) (C := ℂ) (M := V)
      let _ := TauCeti.Comodule.tensor ℂ ℂ 𝔟 V
      refine ⟨0, ?_⟩
      apply TensorProduct.ext'
      intro x u
      rfl

private theorem linearObject_intertwines (X : GKModule.{max a g v} P)
    (V : ModuleCat.{max a g v} ℂ) (f : X.V →ₗ[ℂ] V) :
    IntertwinesRestriction (𝔟).incl ε X (linearObject (𝔤 := 𝔤) V) f := by
  let _ := X.coaction
  constructor
  · intro x u
    have hx : (x : 𝔤) = 0 := (LieSubalgebra.mem_bot _).mp x.property
    rw [show x = 0 from Subtype.ext hx]
    change f (X.action (0 : 𝔤) u) = (0 : V)
    simp only [map_zero, LinearMap.zero_apply]
  · apply LinearMap.ext
    intro u
    change f u ⊗ₜ[ℂ] (1 : ℂ) = (TensorProduct.map f ε) (X.coact u)
    have h := TauCeti.Comodule.lTensor_counit_coact (R := ℂ) (C := A) u
    change (ε).lTensor X.V (X.coact u) = u ⊗ₜ[ℂ] (1 : ℂ) at h
    have e := LinearMap.congr_fun (TensorProduct.map_comp
      f (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : X.V →ₗ[ℂ] X.V) ε) (X.coact u)
    simp only [LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_apply] at e
    change (TensorProduct.map f ε) (X.coact u) = f.rTensor ℂ ((ε).lTensor X.V (X.coact u)) at e
    rw [e, h, LinearMap.rTensor_tmul]

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (V : ModuleCat.{max a g v} ℂ)

local notation "Z" => linearObject (𝔤 := 𝔤) V
local notation "σ" => EnvelopingCoinduction.action 𝔟 (GKModule.action Z)
local notation "evalAtUnit" => EnvelopingCoinduction.counit 𝔟 (GKModule.action Z)

/-- The right adjoint to taking the underlying complex vector space. -/
def injectiveModule : GKModule.{max a g v} P :=
  RationalAdjunction.module.{a, max g v} Z hP σ evalAtUnit ε

abbrev vectorCounit : (injectiveModule.{a, g, v} hP V).V →ₗ[ℂ] V :=
  RationalAdjunction.counit.{a, max g v} Z hP σ evalAtUnit ε

set_option maxHeartbeats 1000000 in
theorem existsUnique_map_injectiveModule (Y : GKModule.{max a g v} P) (f : Y.V →ₗ[ℂ] V) :
    ∃! F : Y.V →ₗ[ℂ] (injectiveModule.{a, g, v} hP V).V,
      Y.Intertwines (injectiveModule.{a, g, v} hP V) F ∧ (vectorCounit.{a, g, v} hP V).comp F = f := by
  have hf := linearObject_intertwines Y V f
  apply RationalAdjunction.existsUnique_lift.{a, max g v} Z hP σ evalAtUnit ε (𝔟).incl Y f hf
  refine ⟨EnvelopingCoinduction.lift 𝔟 (GKModule.action Z) Y.action f hf.1, ⟨?_, ?_⟩, ?_⟩
  · exact EnvelopingCoinduction.lift_intertwines 𝔟 (GKModule.action Z) Y.action f hf.1
  · exact LinearMap.ext (EnvelopingCoinduction.counit_lift 𝔟 (GKModule.action Z) Y.action f hf.1)
  · intro F hF
    exact EnvelopingCoinduction.lift_unique 𝔟 (GKModule.action Z) Y.action f hf.1 hF.1
      (LinearMap.congr_fun hF.2)

/-- Vector-space injectivity and the right adjunction give injective joint modules. -/
theorem isInjective_injectiveModule : (injectiveModule.{a, g, v} hP V).IsInjective := by
  intro X Y i f hi hinj hf
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let e := vectorCounit.{a, g, v} hP V
  obtain ⟨F, ⟨hF, he⟩, _⟩ :=
    existsUnique_map_injectiveModule.{a, g, v} hP V Y ((e.comp f).comp p)
  refine ⟨F, hF, ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_map_injectiveModule.{a, g, v} hP V X (e.comp f)
  have hfi : e.comp (F.comp i) = e.comp f := by
    rw [← LinearMap.comp_assoc, he, LinearMap.comp_assoc, hp, LinearMap.comp_id]
  exact (huniq _ ⟨intertwines_comp hF hi, hfi⟩).trans (huniq f ⟨hf, rfl⟩).symm

include hP in
/-- Every joint module has a monomorphism into an injective joint module. -/
theorem exists_injective_embedding (X : GKModule.{max a g v} P) :
    ∃ (I : GKModule.{max a g v} P) (i : X.V →ₗ[ℂ] I.V),
      I.IsInjective ∧ X.Intertwines I i ∧ Function.Injective i := by
  obtain ⟨i, ⟨hi, he⟩, _⟩ := existsUnique_map_injectiveModule.{a, g, v} hP X.V X LinearMap.id
  refine ⟨injectiveModule.{a, g, v} hP X.V, i, isInjective_injectiveModule.{a, g, v} hP X.V, hi, ?_⟩
  intro x y h
  exact (LinearMap.congr_fun he x).symm.trans
    ((congrArg (vectorCounit.{a, g, v} hP X.V) h).trans (LinearMap.congr_fun he y))

end ClassicalFPP.GKModule
