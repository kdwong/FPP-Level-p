import ClassicalFPP.SectionFiveMinusculeDual
import ClassicalFPP.SectionFiveMinusculeVerma
import ClassicalFPP.SectionFiveHighestEquivalence
import ClassicalFPP.SectionFiveHighestSubmodule

/-! Dominant signed defining-weight shifts in arbitrary irreducible symplectic modules. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

theorem tensor_highestWeight_of_lieEquiv
    {g A B E : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup A] [Module ℂ A] [LieRingModule g A] [LieModule ℂ g A]
    [AddCommGroup B] [Module ℂ B] [LieRingModule g B] [LieModule ℂ g B]
    [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]
    (h p : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h) (e : A ≃ₗ⁅ℂ,g⁆ B)
    (t : A ⊗[ℂ] E) (ht : IsHighestWeightVector h p χ t) :
    IsHighestWeightVector h p χ
      (TensorProduct.LieModule.map e.toLieModuleHom (LieModuleHom.id : E →ₗ⁅ℂ,g⁆ E) t) := by
  let f := TensorProduct.LieModule.map e.toLieModuleHom (LieModuleHom.id : E →ₗ⁅ℂ,g⁆ E)
  have hf : Function.Injective f :=
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ E)).injective
  refine ⟨fun hz ↦ ht.1 (hf (hz.trans f.map_zero.symm)),
    (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro H
    change ⁅(H : g), f t⁆ = χ H • f t
    exact (f.map_lie _ _).symm.trans
      ((congrArg f ((LieModule.mem_weightSpace _ _).mp ht.2.1 H)).trans (f.map_smul _ _))
  · intro X hX
    exact (f.map_lie _ _).symm.trans ((congrArg f (ht.2.2 X hX)).trans f.map_zero)

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "𝔈" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private local instance : Module.Finite ℂ 𝔤 := inferInstance
private local instance : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance
private local instance : LieRingModule 𝔤 𝔈 := LieRingModule.compLieHom 𝔈 minusculeDefiningLieHom
private local instance : LieModule ℂ 𝔤 𝔈 := LieModule.compLieHom 𝔈 minusculeDefiningLieHom

theorem exists_minuscule_tensor_highest
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    [LieModule.IsIrreducible ℂ 𝔤 M]
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : M)
    (hv : IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hshift : Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) :
    ∃ t : M ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t := by
  have hQ := exists_minuscule_finite_verma_quotient μ hμ
  obtain ⟨base, s, H, m, hcoord, hbase, hreg, hpos, hm, hQ⟩ := hQ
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
  have hv' : IsHighestWeightVector 𝔥 (positiveRootSubalgebra 𝔥 H)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v := hpos ▸ hv
  obtain ⟨e, _⟩ := exists_lieModuleEquiv_of_same_root_highestWeight 𝔥 H hreg
    (minusculeRowWeight (fun j ↦ (μ j : ℂ))) (W.mkQ v₀) v htop hv'
  have hT := exists_minuscule_verma_tensor_highest (n := n) (μ := μ) (hμ := hμ)
    (base := base) (s := s) (hcoord := hcoord) (H := H) (hreg := hreg)
    (hbase := hbase) (hpos := hpos) (m := m) (hm := hm) (hb := hb) (hp := hp)
    (d := d) (hd := hd) (hdp := hdp) (F := F) (hF := hF)
  have hT' := hT hq.2 hq.1 σ hshift
  obtain ⟨t, ht⟩ := hT'
  exact ⟨_, tensor_highestWeight_of_lieEquiv 𝔥 P _ e t ht⟩

theorem exists_minuscule_tensor_constituent
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M] [LieModule.IsIrreducible ℂ 𝔤 M]
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : M)
    (hv : IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hshift : Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) :
    ∃ t : M ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
      LieModule.IsIrreducible ℂ 𝔤 (LieSubmodule.lieSpan ℂ 𝔤 {t}) := by
  obtain ⟨t, ht⟩ := exists_minuscule_tensor_highest μ hμ v hv σ hshift
  exact ⟨t, ht, isIrreducible_lieSpan_symplectic_highest _ t ht⟩

theorem lowering_minuscule_constituent_above_one
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M] [LieModule.IsIrreducible ℂ 𝔤 M]
    {q : ℕ} (α : Weight (n + 1)) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (v : M) (hv : IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (α j : ℂ))) v)
    (i : Fin (n + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∃ t : M ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (α j : ℂ)) + minusculeSignedWeight (Sum.inr i)) t ∧
      LieModule.IsIrreducible ℂ 𝔤 (LieSubmodule.lieSpan ℂ 𝔤 {t}) := by
  apply exists_minuscule_tensor_constituent α hα v hv (Sum.inr i)
  have he : minusculeShift α (Sum.inr i) = fun j ↦ (α j : ℤ) - if j = i then 1 else 0 := by
    funext j
    by_cases hj : j = i <;> simp [minusculeShift, hj, sub_eq_add_neg]
  rw [he]
  exact ⟨hshift, lowering_nonnegative_above_one hα hβ i hshift hc⟩

end ClassicalFPP.SectionFive
