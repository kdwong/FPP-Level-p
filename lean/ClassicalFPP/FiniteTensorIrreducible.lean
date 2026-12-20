import ClassicalFPP.SectionFiveQuaternionicFiberIrreducible
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! Irreducibility for a finite family of external tensor factors. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

/-- The finite external tensor product of irreducible finite-dimensional
complex representations is irreducible. The proof quotes the existing
binary tensor-product theorem after separating one factor. -/
theorem irreducible_externalPiTensorProduct
    {ι : Type*} [Finite ι] {G V : ι → Type*} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (δ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, IsIrreducible (δ i)] :
    IsIrreducible (externalPiTensorProduct δ) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    letI : IsEmpty ι := (Nat.card_eq_zero.1 hn).resolve_right (Finite.not_infinite inferInstance)
    let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := V) ι
    letI : IsSimpleModule ℂ (⨂[ℂ] i, V i) :=
      (LinearMap.isSimpleModule_iff_of_bijective e.toLinearMap e.bijective).mpr inferInstance
    letI : Nontrivial (⨂[ℂ] i, V i) := e.toEquiv.nontrivial
    letI : Nontrivial (Subrepresentation (externalPiTensorProduct δ)) :=
      nontrivial_of_ne ⊥ ⊤ (fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h))
    exact ⟨fun P ↦ (eq_bot_or_eq_top P.toSubmodule).imp
      (fun h ↦ Subrepresentation.toSubmodule_injective h)
      (fun h ↦ Subrepresentation.toSubmodule_injective h)⟩
  | succ n ih =>
    letI : Nonempty ι := ((Nat.card_pos_iff (α := ι)).1 (by omega)).1
    let i : ι := Classical.arbitrary ι
    let J := ({i}ᶜ : Set ι)
    let P := ∀ j : J, G j
    let δ₀ := externalPiTensorProduct (fun j : J ↦ δ j)
    have hJ : Nat.card J = n := Set.ncard_compl_of_ncard_eq_add _ (by simpa [J] using hn)
    letI : IsIrreducible δ₀ := ih (fun j : J ↦ δ j) hJ
    let τ := Representation.tprod (δ₀.comp (MonoidHom.fst P (G i)))
      ((δ i).comp (MonoidHom.snd P (G i)))
    have hτ : IsIrreducible τ := irreducible_externalTensorProduct δ₀ (δ i)
    let q := splitFactorProductGroupEquiv G i
    have hq : IsIrreducible (τ.comp q.toMonoidHom) :=
      (irreducible_comp_surjective_iff q.toMonoidHom q.surjective τ).mpr hτ
    exact SectionFive.irreducible_of_equiv
      (externalPiTensorProduct_splitFactorEquiv δ i).symm hq

end ClassicalFPP
