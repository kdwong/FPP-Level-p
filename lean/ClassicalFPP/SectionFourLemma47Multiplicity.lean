import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! A multiplicity criterion for the compact picture in Lemma 4.7. -/

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFour

variable {D H K V Z : Type*} [Group D] [Group H] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The simultaneous eigenspace for a character of a subgroup. -/
def compactCharacterSpace {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ H U) (a : D →* H) (χ : D →* ℂˣ) : Submodule ℂ U :=
  ⨅ d : D, Module.End.eigenspace (ρ (a d)) ((χ d : ℂˣ) : ℂ)

theorem mem_compactCharacterSpace {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ H U) (a : D →* H) (χ : D →* ℂˣ) (x : U) :
    x ∈ compactCharacterSpace ρ a χ ↔ ∀ d, ρ (a d) x = (χ d : ℂ) • x := by
  simp [compactCharacterSpace]

/-- If evaluation on one character vector detects every nonzero map
and its target character space is a line, an occurrence has multiplicity one. -/
theorem compactIntertwining_finrank_one_of_character_vector
    (a : D →* H) (χ : D →* ℂˣ) (ρ : Representation ℂ H V) (σ : Representation ℂ H Z)
    (v : V) (hv : v ∈ compactCharacterSpace ρ a χ)
    (htarget : Module.finrank ℂ (compactCharacterSpace σ a χ) = 1)
    (hdetect : ∀ f : IntertwiningMap ρ σ, f ≠ 0 → f v ≠ 0)
    (hocc : ∃ f : IntertwiningMap ρ σ, f ≠ 0) :
    Module.finrank ℂ (IntertwiningMap ρ σ) = 1 := by
  let W := compactCharacterSpace σ a χ
  have hW (f : IntertwiningMap ρ σ) : f v ∈ W :=
    (mem_compactCharacterSpace σ a χ _).mpr (fun d ↦ by
      rw [← f.isIntertwining, (mem_compactCharacterSpace ρ a χ v).mp hv d, map_smul])
  let J : IntertwiningMap ρ σ →ₗ[ℂ] W :=
    { toFun := fun f ↦ ⟨f v, hW f⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hJ : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro f hf
    change f = 0
    by_contra hn
    exact hdetect f hn (congrArg Subtype.val (LinearMap.mem_ker.mp hf))
  letI : Module.Finite ℂ W := Module.finite_of_finrank_eq_succ htarget
  letI : Module.Finite ℂ (IntertwiningMap ρ σ) := Module.Finite.of_injective J hJ
  obtain ⟨f, hf⟩ := hocc
  letI : Nontrivial (IntertwiningMap ρ σ) := nontrivial_of_ne f 0 hf
  have hle := LinearMap.finrank_le_finrank_of_injective hJ
  have hpos : 0 < Module.finrank ℂ (IntertwiningMap ρ σ) := Module.finrank_pos
  change Module.finrank ℂ (IntertwiningMap ρ σ) ≤ Module.finrank ℂ (compactCharacterSpace σ a χ) at hle
  omega

/-- A character line in the source detects every nonzero map whose image
contains that character. If the inducing character space is also a line,
Frobenius reciprocity gives multiplicity one as soon as an occurrence
has been established. -/
theorem compactInduced_multiplicity_one_of_character_lines
    (i : H →* K) (a : D →* H) (χ : D →* ℂˣ)
    (ρ : Representation ℂ K V) (σ : Representation ℂ H Z)
    [IsSemisimpleRepresentation (ρ.comp i)]
    (hsource : Module.finrank ℂ (compactCharacterSpace (ρ.comp i) a χ) = 1)
    (htarget : Module.finrank ℂ (compactCharacterSpace σ a χ) = 1)
    (himage : ∀ f : IntertwiningMap (ρ.comp i) σ, f ≠ 0 →
      ∃ y : compactCharacterSpace σ a χ, y ≠ 0 ∧ (y : Z) ∈ f.range)
    (hocc : ∃ f : IntertwiningMap (ρ.comp i) σ, f ≠ 0) :
    Module.finrank ℂ (ρ.IntertwiningMap (coind i σ)) = 1 := by
  let L := compactCharacterSpace (ρ.comp i) a χ
  let L' := compactCharacterSpace σ a χ
  have hL : L ≠ ⊥ := by
    intro he
    change Module.finrank ℂ L = 1 at hsource
    rw [he] at hsource
    simp at hsource
  obtain ⟨v, hv, hv0⟩ := L.ne_bot_iff.mp hL
  let u : L := ⟨v, hv⟩
  have hu : u ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hf (f : IntertwiningMap (ρ.comp i) σ) : f v ∈ L' :=
    (mem_compactCharacterSpace σ a χ _).mpr (fun d ↦ by
      rw [← f.isIntertwining, (mem_compactCharacterSpace (ρ.comp i) a χ v).mp hv d, map_smul])
  let F : IntertwiningMap (ρ.comp i) σ →ₗ[ℂ] L' :=
    { toFun := fun f ↦ ⟨f v, hf f⟩
      map_add' := fun f g ↦ Subtype.ext rfl
      map_smul' := fun c f ↦ Subtype.ext rfl }
  have hFinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro f hf'
    have hfv : f v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf')
    change f = 0
    by_contra hne
    obtain ⟨y, hy, hyR⟩ := himage f hne
    obtain ⟨x, hx⟩ := hyR
    obtain ⟨C, hC⟩ := exists_isCompl f.ker
    have htop : f.ker.toSubmodule ⊔ C.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule hC.sup_eq_top
    have hdis : f.ker.toSubmodule ⊓ C.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
    have hxmem : x ∈ f.ker.toSubmodule ⊔ C.toSubmodule := htop ▸ Submodule.mem_top
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hxmem
    have hx₀' : f x₀ = 0 := hx₀
    have hx₁' : f x₁ = (y : Z) := by
      rw [map_add] at hx
      change f x₀ + f x₁ = (y : Z) at hx
      rwa [hx₀', zero_add] at hx
    have hxL : x₁ ∈ L := (mem_compactCharacterSpace (ρ.comp i) a χ _).mpr (fun d ↦ by
      apply sub_eq_zero.mp
      have hker :
          (ρ.comp i) (a d) x₁ - (χ d : ℂ) • x₁ ∈ f.ker.toSubmodule := by
        change f ((ρ.comp i) (a d) x₁ - (χ d : ℂ) • x₁) = 0
        rw [map_sub, f.isIntertwining, map_smul, hx₁',
          (mem_compactCharacterSpace σ a χ y).mp y.property d, sub_self]
      have hmem : (ρ.comp i) (a d) x₁ - (χ d : ℂ) • x₁ ∈
          f.ker.toSubmodule ⊓ C.toSubmodule :=
        ⟨hker, C.toSubmodule.sub_mem (C.apply_mem_toSubmodule _ hx₁) (C.toSubmodule.smul_mem _ hx₁)⟩
      rw [hdis] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hsource ⟨x₁, hxL⟩
    have he : x₁ = c • v := congrArg Subtype.val hc.symm
    rw [he, map_smul, hfv, smul_zero] at hx₁'
    exact hy (Subtype.ext hx₁'.symm)
  have : Module.Finite ℂ L' := Module.finite_of_finrank_eq_succ htarget
  have hle := LinearMap.finrank_le_finrank_of_injective (f := F) hFinj
  have : Module.Finite ℂ (IntertwiningMap (ρ.comp i) σ) :=
    Module.Finite.of_injective F hFinj
  obtain ⟨f, hf0⟩ := hocc
  have : Nontrivial (IntertwiningMap (ρ.comp i) σ) := nontrivial_of_ne f 0 hf0
  have hp : 0 < Module.finrank ℂ (IntertwiningMap (ρ.comp i) σ) := Module.finrank_pos
  have hd : Module.finrank ℂ (IntertwiningMap (ρ.comp i) σ) = 1 := by
    change Module.finrank ℂ _ ≤ Module.finrank ℂ (compactCharacterSpace σ a χ) at hle
    omega
  exact ((coinducedIntertwiningEquiv i ρ σ).finrank_eq).trans hd

end ClassicalFPP.SectionFour

