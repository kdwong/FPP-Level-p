import ClassicalFPP.SectionFiveMinusculeOccurrence
import ClassicalFPP.SectionFiveMinusculeTensorCoefficient

/-! The normalized highest coefficient in an arbitrary irreducible compact row. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

private theorem tensor_coefficient_transport
    {V M E : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [AddCommGroup E] [Module ℂ E]
    (e : V ≃ₗ[ℂ] M) (l : Module.Dual ℂ V) (t : V ⊗[ℂ] E) :
    tensorDualHomLinearEquiv M E
      (TensorProduct.map e.toLinearMap LinearMap.id t) (l.comp e.symm.toLinearMap) =
        tensorDualHomLinearEquiv V E t l := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      tensorDualHomLinearEquiv_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "U₊" => UniversalEnvelopingAlgebra ℂ P
local notation "𝔈" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private local instance normalizedCoefficientFinite : Module.Finite ℂ 𝔤 := inferInstance
private local instance normalizedCoefficientTriangular : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance
private local instance normalizedCoefficientDefiningLieRingModule : LieRingModule 𝔤 𝔈 :=
  LieRingModule.compLieHom 𝔈 minusculeDefiningLieHom
private local instance normalizedCoefficientDefiningLieModule : LieModule ℂ 𝔤 𝔈 :=
  LieModule.compLieHom 𝔈 minusculeDefiningLieHom

/-- Each admissible signed shift has a highest tensor whose contraction with
the normalized highest coefficient is precisely the prescribed defining
basis vector. The coefficient annihilates the opposite nilpotent algebra. -/
theorem exists_minuscule_tensor_normalized_coefficient
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M] [LieModule.IsIrreducible ℂ 𝔤 M]
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : M)
    (hv : IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hshift : Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) :
    ∃ H : 𝔥, (∀ α : (𝔥).root, (α.1 H).re ≠ 0) ∧
      P = positiveRootSubalgebra 𝔥 H ∧
      ∃ l : Module.Dual ℂ M, l v = 1 ∧
        (∀ Y : 𝔥, ∀ w : M,
          l ⁅(Y : 𝔤), w⁆ = minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y * l w) ∧
        (∀ X : positiveRootSubalgebra 𝔥 (-H), ∀ w : M, l ⁅(X : 𝔤), w⁆ = 0) ∧
        ∃ t : M ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
          (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
          tensorDualHomLinearEquiv M 𝔈 t l = Pi.single σ 1 := by
  obtain ⟨base, s, H, m, hcoord, hbase, hreg, hpos, hm, hQ⟩ :=
    exists_minuscule_finite_verma_quotient μ hμ
  obtain ⟨hb, hp, d, F, hd, hdp, hF, hQ⟩ := hQ
  let b := nonnegativeRootSubalgebra 𝔥 H
  let v₀ := compactLieInducedGenerator b d (1 : ℂ)
  let W : Submodule U (compactLieInducedModule b d) :=
    Submodule.span U (Set.range fun i : base.support ↦ (ι (F i : 𝔤) : U) ^ (m i + 1) • v₀)
  let V := compactLieInducedModule b d ⧸ W
  have hq : W.mkQ v₀ ≠ 0 ∧ Module.Finite ℂ V := hQ
  letI : Module.Finite ℂ V := hq.2
  letI : IsSimpleModule U V := isSimpleModule_finite_symplectic_verma_quotient
    (n := n) base s hcoord H hreg hbase μ hμ hb hp d hd hdp W hq.2 hq.1
  letI := asLieRingModule ℂ 𝔤 V
  letI := asLieModule ℂ 𝔤 V
  haveI : LieModule.IsIrreducible ℂ 𝔤 V :=
    (lieSubmoduleOrderIso (R := ℂ) (L := 𝔤) (M := V) (fun _ _ ↦ rfl)).isSimpleOrder
  have htop : IsHighestWeightVector 𝔥 (positiveRootSubalgebra 𝔥 H)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) (W.mkQ v₀) := by
    refine ⟨hq.1, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      exact (verma_quotient_generator_action b d W ((𝔥).inclusion hb Y)).trans
        (congrArg (fun c : ℂ ↦ c • W.mkQ v₀) (hd Y))
    · intro X hX
      exact (verma_quotient_generator_action b d W
        ((positiveRootSubalgebra 𝔥 H).inclusion hp ⟨X, hX⟩)).trans
          (by rw [hdp, zero_smul])
  obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_root_highestWeight 𝔥 H hreg
    (minusculeRowWeight (fun j ↦ (μ j : ℂ))) (W.mkQ v₀) v htop (hpos ▸ hv)
  letI : Module U₊ (Module.Dual ℂ V) := asModule ℂ P (Module.Dual ℂ V)
  letI := isScalarTower_asModule ℂ P (Module.Dual ℂ V)
  obtain ⟨l₀, hl₀, hH, hN, a, ha⟩ :=
    exists_minuscule_dual_presentation (n := n) μ hμ base s hcoord H hreg
      hbase hpos m hm hb hp d hd hdp F hF hq.2 hq.1
  obtain ⟨t₀, ht₀, hc₀⟩ := exists_minuscule_tensor_highest_with_coefficient
    (fun X φ ↦ asModule_ι_smul ℂ P (Module.Dual ℂ V) X φ)
    μ hμ l₀ a ha hH σ hshift
  let l : Module.Dual ℂ M := l₀.comp e.symm.toLinearMap
  refine ⟨H, hreg, hpos, l, ?_, ?_, ?_, _,
    tensor_highestWeight_of_lieEquiv 𝔥 P _ e t₀ ht₀, ?_⟩
  · change l₀ (e.symm v) = 1
    have hev : e.symm v = W.mkQ v₀ :=
      (congrArg e.symm he).symm.trans (e.symm_apply_apply (W.mkQ v₀))
    exact (congrArg l₀ hev).trans hl₀
  · intro Y w
    have h := congrArg (fun φ : Module.Dual ℂ V ↦ φ (e.symm w)) (hH Y)
    change -l₀ ⁅(Y : 𝔤), e.symm w⁆ =
      -(minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y) • l₀ (e.symm w) at h
    change l₀ (e.symm ⁅(Y : 𝔤), w⁆) =
      minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y * l₀ (e.symm w)
    have hlie : e.symm ⁅(Y : 𝔤), w⁆ = ⁅(Y : 𝔤), e.symm w⁆ :=
      e.symm.map_lie (Y : 𝔤) w
    have hscalar : l₀ ⁅(Y : 𝔤), e.symm w⁆ =
        minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y * l₀ (e.symm w) :=
      neg_injective (by simpa only [smul_eq_mul, neg_mul] using h)
    exact (congrArg l₀ hlie).trans hscalar
  · intro X w
    have h := congrArg (fun φ : Module.Dual ℂ V ↦ φ (e.symm w)) (hN X)
    change -l₀ ⁅(X : 𝔤), e.symm w⁆ = 0 at h
    change l₀ (e.symm ⁅(X : 𝔤), w⁆) = 0
    have hlie : e.symm ⁅(X : 𝔤), w⁆ = ⁅(X : 𝔤), e.symm w⁆ :=
      e.symm.map_lie (X : 𝔤) w
    exact (congrArg l₀ hlie).trans (neg_eq_zero.mp h)
  · exact (tensor_coefficient_transport e.toLinearEquiv l₀ t₀).trans hc₀

end ClassicalFPP.SectionFive
