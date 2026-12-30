import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.AdmissibleSchur
import ClassicalFPP.ExternalTensorMultiplicities
import ClassicalFPP.FiniteIsotypicSchur
import ClassicalFPP.ProductMultiplicityPair
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductIrreducibility

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 1
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

open Langlands.RealCoveringGroups WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

universe u

section OnePair

variable {A g G : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g] [Group G]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] (M : Representations.{u} P)
  (ε : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)

local notation "ρ" => (pointRepresentation M.coaction).comp ε
local notation "J" => jointActionAlgebra ρ M.action

include hε in
private theorem jointAction_simple_of_pairIrreducible (hM : M.IsIrreducible) : IsSimpleModule J M.V := by
  letI : Nontrivial M.V := hM.1
  apply (isSimpleModule_jointActionModule_iff ρ M.action).mpr
  intro S hK hL
  letI := M.coaction
  let T := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε M.coaction S hK
  rcases hM.2 T hL with h | h
  · exact Or.inl (congrArg TauCeti.Subcomodule.toSubmodule h)
  · exact Or.inr (congrArg TauCeti.Subcomodule.toSubmodule h)

include hε in
private theorem jointAction_scalar_of_admissible (hM : M.IsIrreducible)
    (hfin : HasFiniteMultiplicities M.coaction) (f : Module.End J M.V) :
    ∃ a : ℂ, ∀ v : M.V, f v = a • v := by
  letI : Nontrivial M.V := hM.1
  letI := jointAction_simple_of_pairIrreducible M ε hε hM
  letI := M.coaction
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType M.coaction
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun x y h ↦ hε x y (fun k ↦ h (ε k).ofConv)
  letI := τ.isotypic_finite M.coaction hA hfin
  have hne : τ.isotypic M.coaction ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (τ.isotypic_nontrivial_of_occurs M.coaction hτ)
  refine endomorphism_scalar_of_finite_stable_subspace _ hne (fun F v hv ↦ ?_) f
  have hF : (F.restrictScalars ℂ).rTensor _ ∘ₗ M.coact = M.coact ∘ₗ F.restrictScalars ℂ := by
    apply colinear_of_separatingPoints (fun k ↦ (ε k).ofConv) hε
    intro k w
    exact F.map_smul (jointActionCompactHom ρ M.action k) w
  exact τ.map_isotypic_le M.coaction M.coaction ⟨F.restrictScalars ℂ, hF⟩ ⟨v, hv, rfl⟩

include hε in
private theorem pair_finiteGeneration_of_irreducible (hM : M.IsIrreducible) :
    IsFinitelyGeneratedLieAction M.action := by
  letI := jointAction_simple_of_pairIrreducible M ε hε hM
  change IsFinitelyGeneratedLieAction (jointActionModuleLieHom ρ M.action M.V)
  apply isFinitelyGeneratedLieAction_jointActionModuleLieHom_of_simple ρ M.action
  · intro k X
    exact ⟨atPoint (ε k).ofConv P.adjoint X,
      LinearMap.ext fun v ↦ M.atPoint_action (ε k).ofConv X v⟩
  · rw [algebraActionRepresentation_jointActionCompactHom]
    apply ComplexAffineGroup.locallyFinite_of_orbits
    intro v
    obtain ⟨S,hv,hS⟩ := M.isGK.1.1 v
    refine ⟨S.toSubmodule,hS,fun k ↦ ?_⟩
    obtain ⟨a,ha⟩ := R.point_surjective (ε k).ofConv
    change atPoint (ε k).ofConv M.coaction v ∈ S.toSubmodule
    rw [← ha,← R.action_apply,Representations.action_coaction]
    exact S.apply_mem_toSubmodule a hv

end OnePair

section Product

variable {A B g h G H : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [Group G] [Group H]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  (M : Representations.{u} P) (N : Representations.{u} Q)
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))
  (h₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
  (h₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))

local notation "C" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "T" => productPairTensor P Q hC M N
local notation "ε" => productPointHom A B ε₁ ε₂
local notation "ρ₁" => (pointRepresentation M.coaction).comp ε₁
local notation "ρ₂" => (pointRepresentation N.coaction).comp ε₂
local notation "Ext[" a "," b "]" =>
  Representation.tprod ((a).comp (MonoidHom.fst G H)) ((b).comp (MonoidHom.snd G H))

private theorem productPairTensor_pointRepresentation :
    (pointRepresentation (B := (C)) (T).coaction).comp (ε) = Ext[ρ₁,ρ₂] := by
  apply MonoidHom.ext
  rintro ⟨k, l⟩
  apply TensorProduct.ext'
  intro x y
  change atPoint ((ε) (k, l)).ofConv (T).coaction (x ⊗ₜ[ℂ] y) =
    atPoint (ε₁ k).ofConv M.coaction x ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv N.coaction y
  have ht := productPairTensor_atPoint P Q hC M N ((ε) (k, l)).ofConv x y
  rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
  exact ht

private theorem invariant_under_generated_algebra {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (f : Module.End ℂ U →ₐ[ℂ] Module.End ℂ V)
    {s : Set (Module.End ℂ U)} (hs : ∀ a ∈ s, ∀ x ∈ S, f a x ∈ S)
    {a : Module.End ℂ U} (ha : a ∈ Algebra.adjoin ℂ s) : ∀ x ∈ S, f a x ∈ S := by
  refine Algebra.adjoin_induction (p := fun b _ ↦ ∀ x ∈ S, f b x ∈ S) hs ?_ ?_ ?_ ha
  · intro a x hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a hx
  · intro a b _ _ ha hb x hx
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha x hx) (hb x hx)
  · intro a b _ _ ha hb x hx
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb x hx)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
include h₁ h₂ in
/-- The product of irreducible admissible factors is irreducible for the
actual Lie and rational compact actions. -/
theorem productPairTensor_irreducible (hM : M.IsIrreducible) (hN : N.IsIrreducible)
    (hf : HasFiniteMultiplicities M.coaction) : (T).IsIrreducible := by
  letI : Nontrivial M.V := hM.1
  letI : Nontrivial N.V := hN.1
  letI := jointAction_simple_of_pairIrreducible M ε₁ h₁ hM
  letI := jointAction_simple_of_pairIrreducible N ε₂ h₂ hN
  letI := (T).coaction
  refine ⟨(Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right ℂ M.V).mpr hN.1, ?_⟩
  intro S hS
  let J₁ := jointActionAlgebra (ρ₁) M.action
  let J₂ := jointActionAlgebra (ρ₂) N.action
  let e₁ : Module.End ℂ M.V →ₐ[ℂ] Module.End ℂ (M.V ⊗[ℂ] N.V) := Module.End.rTensorAlgHom ℂ M.V N.V
  let e₂ : Module.End ℂ N.V →ₐ[ℂ] Module.End ℂ (M.V ⊗[ℂ] N.V) := Module.End.lTensorAlgHom ℂ N.V M.V
  have hK (k : G × H) (x : (T).V) (hx : x ∈ S) : Ext[ρ₁,ρ₂] k x ∈ S := by
    rw [← productPairTensor_pointRepresentation M N ε₁ ε₂ hC]
    exact S.rid_lTensor_coact_mem ((ε) k).ofConv.toLinearMap hx
  have hleft (a : J₁) (x : (T).V) (hx : x ∈ S) : e₁ a.val x ∈ S := by
    apply invariant_under_generated_algebra S.toSubmodule e₁ ?_ a.property x hx
    rintro _ (⟨k, rfl⟩ | ⟨X, rfl⟩) v hv
    · have hcompact : e₁ ((ρ₁) k) = Ext[ρ₁,ρ₂] (k, 1) := by
        change TensorProduct.map ((ρ₁) k) (LinearMap.id) =
          TensorProduct.map ((ρ₁) k) ((ρ₂) 1)
        rw [map_one, Module.End.one_eq_id]
      exact (LinearMap.congr_fun hcompact v).symm ▸ hK (k, 1) v hv
    · have he : e₁ (M.action X) = (T).action (X, 0) := by
        apply TensorProduct.ext'
        intro x y
        change M.action X x ⊗ₜ[ℂ] y = (T).action (X, 0) (x ⊗ₜ[ℂ] y)
        have ht := productPairTensor_action_tmul P Q hC M N (X, 0) x y
        have hz : N.action (0 : h) y = 0 := by
          calc
            N.action (0 : h) y = (0 : Module.End ℂ N.V) y :=
              congrArg (fun a : Module.End ℂ N.V ↦ a y) N.action.map_zero
            _ = 0 := rfl
        change (T).action (X, 0) (x ⊗ₜ[ℂ] y) =
          M.action X x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] N.action (0 : h) y at ht
        rw [hz, TensorProduct.tmul_zero, add_zero] at ht
        exact ht.symm
      exact (LinearMap.congr_fun he v).symm ▸ hS (X, 0) v hv
  have hright (a : J₂) (x : (T).V) (hx : x ∈ S) : e₂ a.val x ∈ S := by
    apply invariant_under_generated_algebra S.toSubmodule e₂ ?_ a.property x hx
    rintro _ (⟨k, rfl⟩ | ⟨X, rfl⟩) v hv
    · have hcompact : e₂ ((ρ₂) k) = Ext[ρ₁,ρ₂] (1, k) := by
        change TensorProduct.map (LinearMap.id) ((ρ₂) k) =
          TensorProduct.map ((ρ₁) 1) ((ρ₂) k)
        rw [map_one, Module.End.one_eq_id]
      exact (LinearMap.congr_fun hcompact v).symm ▸ hK (1, k) v hv
    · have he : e₂ (N.action X) = (T).action (0, X) := by
        apply TensorProduct.ext'
        intro x y
        change x ⊗ₜ[ℂ] N.action X y = (T).action (0, X) (x ⊗ₜ[ℂ] y)
        have ht := productPairTensor_action_tmul P Q hC M N (0, X) x y
        have hz : M.action (0 : g) x = 0 := by
          calc
            M.action (0 : g) x = (0 : Module.End ℂ M.V) x :=
              congrArg (fun a : Module.End ℂ M.V ↦ a x) M.action.map_zero
            _ = 0 := rfl
        change (T).action (0, X) (x ⊗ₜ[ℂ] y) =
          M.action (0 : g) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] N.action X y at ht
        rw [hz, TensorProduct.zero_tmul, zero_add] at ht
        exact ht.symm
      exact (LinearMap.congr_fun he v).symm ▸ hS (0, X) v hv
  have hcases := eq_bot_or_eq_top_of_tensor_invariant
    (A := J₁) (B := J₂) (V := M.V) (W := N.V)
    (jointAction_scalar_of_admissible M ε₁ h₁ hM hf) S.toSubmodule hleft hright
  rcases hcases with hs | hs
  · exact Or.inl (TauCeti.Subcomodule.ext fun v ↦ by change v ∈ S.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ _); rw [hs])
  · exact Or.inr (TauCeti.Subcomodule.ext fun v ↦ by change v ∈ S.toSubmodule ↔ v ∈ (⊤ : Submodule ℂ _); rw [hs])

include h₁ h₂ in
private theorem productPairTensor_finiteMultiplicities
    (hM : HasFiniteMultiplicities M.coaction) (hN : HasFiniteMultiplicities N.coaction) :
    HasFiniteMultiplicities (T).coaction := by
  intro d c hc
  let τ : CompactType (A ⊗[ℝ] B) := ⟨d, c, hc⟩
  obtain ⟨τ₁, τ₂, ⟨E⟩⟩ := productCompactType_rational_externalTensor ε₁ ε₂ h₁ h₂ τ
  let π₁ : Representation ℂ G (Fin τ₁.dim → ℂ) := (pointRepresentation τ₁.action).comp ε₁
  let π₂ : Representation ℂ H (Fin τ₂.dim → ℂ) := (pointRepresentation τ₂.action).comp ε₂
  let π : Representation ℂ (G × H) (Fin d → ℂ) :=
    (pointRepresentation (B := (C)) (V := Fin d → ℂ) c).comp (ε)
  let R : Representation ℂ (G × H) (T).V :=
    (pointRepresentation (B := (C)) (T).coaction).comp (ε)
  letI := M.coaction
  letI := N.coaction
  letI := τ₁.action
  letI := τ₂.action
  letI := (T).coaction
  letI := c
  letI := hM τ₁.dim τ₁.action τ₁.simple
  letI := hN τ₂.dim τ₂.action τ₂.simple
  letI : Module.Finite ℂ (π₁.IntertwiningMap (ρ₁)) :=
    Module.Finite.equiv (restrictionHomEquiv ε₁ h₁ τ₁.action M.coaction)
  letI : Module.Finite ℂ (π₂.IntertwiningMap (ρ₂)) :=
    Module.Finite.equiv (restrictionHomEquiv ε₂ h₂ τ₂.action N.coaction)
  letI hfiniteTensor : Module.Finite ℂ ((Ext[π₁,π₂]).IntertwiningMap (Ext[ρ₁,ρ₂])) :=
    Module.Finite.equiv (externalTensorIntertwiningEquiv π₁ π₂ (ρ₁) (ρ₂))
  have hR : R = Ext[ρ₁,ρ₂] := productPairTensor_pointRepresentation M N ε₁ ε₂ hC
  letI : Module.Finite ℂ ((Ext[π₁,π₂]).IntertwiningMap R) := hR.symm ▸ hfiniteTensor
  let F : π.IntertwiningMap R →ₗ[ℂ] (Ext[π₁,π₂]).IntertwiningMap R :=
    { toFun := fun f ↦ f.comp E.toIntertwiningMap
      map_add' := fun f g ↦ by ext; rfl
      map_smul' := fun a f ↦ by ext; rfl }
  letI : Module.Finite ℂ (π.IntertwiningMap R) := Module.Finite.of_injective F (by
    intro f g hfg
    apply DFunLike.ext
    intro x
    obtain ⟨y, hy⟩ := E.toLinearEquiv.surjective x
    have hp := DFunLike.congr_fun hfg y
    change f (E.toLinearEquiv y) = g (E.toLinearEquiv y) at hp
    simpa only [hy] using hp)
  exact Module.Finite.equiv (restrictionHomEquiv (ε) (productPointHom_separating A B ε₁ ε₂ h₁ h₂)
    c (T).coaction).symm

include h₁ h₂ in
/-- The actual external tensor of two irreducible Harish-Chandra
modules is again an irreducible Harish-Chandra module. -/
theorem productPairTensor_harishChandra (hM : M.IsIrreducible) (hN : N.IsIrreducible)
    (hf : M.IsHarishChandra) (hg : N.IsHarishChandra) :
    (T).IsHarishChandra ∧ (T).IsIrreducible := by
  have ha := M.admissible hf
  have hT := productPairTensor_irreducible M N ε₁ ε₂ h₁ h₂ hC hM hN ha
  refine ⟨(T).isHarishChandra_iff.mpr ⟨?_,
    productPairTensor_finiteMultiplicities M N ε₁ ε₂ h₁ h₂ hC ha (N.admissible hg)⟩, hT⟩
  exact pair_finiteGeneration_of_irreducible (T) (ε)
    (productPointHom_separating A B ε₁ ε₂ h₁ h₂) hT

end Product

end ClassicalFPP
