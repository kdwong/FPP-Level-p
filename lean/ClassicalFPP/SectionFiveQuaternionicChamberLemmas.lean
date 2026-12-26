import ClassicalFPP.SectionFiveMinusculeLongRaising
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.SectionFiveMinusculeIndependentLines
import ClassicalFPP.SectionFiveMinusculeLineSurjective
import ClassicalFPP.SectionFiveQuaternionicRationalLinePrimitive
import ClassicalFPP.SectionFiveQuaternionicEndLineCorrection
import ClassicalFPP.SectionSixResidualHighest
import TauCeti.Algebra.Lie.Sl2.Classification
import Mathlib.Tactic.Module

/-! Rank-one and coefficient arguments for quaternionic chamber injectivity. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

theorem coinduced_intertwiner_eq_of_counit {l k V W : Type} [LieRing l] [LieAlgebra ℂ l]
    [LieRing k] [LieAlgebra ℂ k] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (q : LieSubalgebra ℂ l) (i : k →ₗ⁅ℂ⁆ l)
    (hspan : q.toSubmodule ⊔ i.range.toSubmodule = ⊤)
    (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V) (d : q →ₗ⁅ℂ⁆ Module.End ℂ W)
    (A B : V →ₗ[ℂ] envelopingCoinduced q d)
    (ha : ∀ X v, A (ρ X v) = EnvelopingCoinduction.action q d (i X) (A v))
    (hb : ∀ X v, B (ρ X v) = EnvelopingCoinduction.action q d (i X) (B v))
    (he : ∀ v, EnvelopingCoinduction.counit q d (A v) = EnvelopingCoinduction.counit q d (B v))
    (v : V) : A v = B v := by
  have hz : A - B = 0 := OrdinaryInduction.coinduced_compactMap_eq_zero_of_counit
    q i hspan ρ d (A - B)
    (fun X w ↦ by simp only [LinearMap.sub_apply, ha, hb, map_sub])
    (fun w ↦ by rw [LinearMap.sub_apply, map_sub, he, sub_self])
  exact LinearMap.congr_fun (sub_eq_zero.mp hz) v

theorem dominantRow_eq_zero_or_single_of_sum {m : ℕ} (ξ : Weight (m + 1)) (hξ : Antitone ξ)
    (hdegree : (∑ j, ξ j) = 0 ∨ (∑ j, ξ j) = 1) :
    ξ = 0 ∨ ξ = Pi.single (0 : Fin (m + 1)) 1 := by
  rcases hdegree with hzero | hone
  · left
    funext j
    have hle : ξ j ≤ ∑ k, ξ k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    change ξ j = 0
    omega
  · right
    have hhead : 0 < ξ 0 := by
      by_contra hn
      have hall (j : Fin (m + 1)) : ξ j = 0 := by
        have h := hξ (Fin.zero_le j)
        omega
      have hz : (∑ j, ξ j) = 0 := by simp only [hall, Finset.sum_const_zero]
      omega
    have hsum : ξ 0 + ∑ j : Fin m, ξ j.succ = 1 := by
      simpa only [Fin.sum_univ_succ] using hone
    have htail (j : Fin m) : ξ j.succ = 0 := by
      have hle : ξ j.succ ≤ ∑ k : Fin m, ξ k.succ :=
        Finset.single_le_sum (f := fun k : Fin m ↦ ξ k.succ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    funext j
    cases j using Fin.cases with
    | zero =>
      simpa [Pi.single_apply] using (show ξ (0 : Fin (m + 1)) = 1 by omega)
    | succ j => simp [Pi.single_apply, htail]

theorem symplecticRankOne_symmetricPowerEquiv {M : Type}
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin 1) ℂ) M]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) M]
    [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) M]
    (r : ℕ) (v : M)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin 1))
      (minusculePositiveAlgebra 0)
      (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) v) :
    ∃ e : Sym[ℂ]^r (ℂ × ℂ) ≃ₗ[ℂ] M,
      ∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
        e (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y w) =
          ⁅Y, e w⁆ := by
  let g := LieAlgebra.Symplectic.sp (Fin 1) ℂ
  let a := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let b := TauCeti.slFinTwoBasis ℂ
  let ρ := LieModule.toEnd ℂ g M
  let d := ρ.comp (minusculeLineLieHom (0 : Fin 1))
  letI : LieRingModule a M := LieRingModule.compLieHom M d
  letI : LieModule ℂ a M := LieModule.compLieHom M d
  letI : LieModule.IsIrreducible ℂ a M :=
    SectionSix.lieModule_irreducible_comp_surjective (minusculeLineLieHom (0 : Fin 1))
      minusculeLineLieHom_rank_one_surjective
  letI : LieRingModule a (Sym[ℂ]^r (ℂ × ℂ)) :=
    LieRingModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction r)
  letI : LieModule ℂ a (Sym[ℂ]^r (ℂ × ℂ)) :=
    LieModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction r)
  letI : LieModule.IsIrreducible ℂ a (Sym[ℂ]^r (ℂ × ℂ)) :=
    quaternionicCompactLineSymmetric_lieIrreducible r
  have ht : IsSl2Triple (b 2) (b 0) (b 1) := by
    simpa only [b, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
      TauCeti.slFinTwoBasis_two] using
      (TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))
  have hspan : ht.toLieSubalgebra ℂ = ⊤ := by
    simpa only [b, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
      TauCeti.slFinTwoBasis_two] using
      (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
        (zero_ne_one : (0 : Fin 2) ≠ 1))
  have hHv : ⁅b 2, v⁆ = (r : ℂ) • v := by
    change ρ (minusculeLineLieHom (0 : Fin 1) (b 2)) v = _
    rw [minusculeLineLieHom_basis]
    have h := (LieModule.mem_weightSpace _ _).mp hv.2.1
      (minusculeDiagonal (Pi.single (0 : Fin 1) 1))
    simp only [minusculeRowWeight_diagonal, Fin.sum_univ_one, Pi.single_eq_same, mul_one] at h
    exact h
  have hEv : ⁅b 0, v⁆ = 0 := by
    change ρ (minusculeLineLieHom (0 : Fin 1) (b 0)) v = 0
    rw [minusculeLineLieHom_basis]
    exact hv.2.2 _ (minusculeLongRoot_mem_positive 0 (0 : Fin 1))
  have Pv : ht.HasPrimitiveVectorWith v (r : ℂ) :=
    { ne_zero := hv.1, lie_h := hHv, lie_e := hEv }
  have Pw : ht.HasPrimitiveVectorWith (quaternionicLineComplexHighest r) (r : ℂ) :=
    { ne_zero := (quaternionicCompactLineSymmetric_primitive r).1
      lie_h := (quaternionicCompactLineSymmetric_primitive r).2.1
      lie_e := (quaternionicCompactLineSymmetric_primitive r).2.2 }
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_of_hasPrimitiveVectorWith
    (n := r) hspan Pw Pv
  refine ⟨e.toLinearEquiv, fun Y w ↦ ?_⟩
  obtain ⟨X, rfl⟩ := minusculeLineLieHom_rank_one_surjective Y
  exact e.map_lie X w

theorem lineIntertwiner_nonzero_on_first_vector (r k : ℕ)
    (φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ))
    (hφ : φ ≠ 0)
    (hline : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z,
      φ (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
        quaternionicCompactLineSymmetricLieAction k X (φ z)) :
    ∃ z : Sym[ℂ]^r (ℂ × ℂ), φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] z) ≠ 0 := by
  let u : ℂ × ℂ := (1, 0)
  let v : ℂ × ℂ := (0, 1)
  change ∃ z : Sym[ℂ]^r (ℂ × ℂ), φ (u ⊗ₜ[ℂ] z) ≠ 0
  by_contra! he
  have hf (z : Sym[ℂ]^r (ℂ × ℂ)) : φ (v ⊗ₜ[ℂ] z) = 0 := by
    have h := hline (TauCeti.slFinTwoBasis ℂ 1) (u ⊗ₜ[ℂ] z)
    simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      show u = ((1, 0) : ℂ × ℂ) from rfl, quaternionicEndDefiningLowering,
      ← TensorProduct.smul_tmul', map_smul] at h
    change (1 / 2 : ℂ) • φ (v ⊗ₜ[ℂ] z) +
        φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
          (TauCeti.slFinTwoBasis ℂ 1) z) =
      quaternionicCompactLineSymmetricLieAction k (TauCeti.slFinTwoBasis ℂ 1)
        (φ (u ⊗ₜ[ℂ] z)) at h
    rw [he, he, map_zero, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  apply hφ
  apply TensorProduct.ext'
  intro y z
  have hy : y = y.1 • u + y.2 • v := by
    exact Prod.ext (by simp [u, v]) (by simp [u, v])
  rw [hy, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_add, map_smul, map_smul, he, hf, smul_zero, smul_zero, add_zero, LinearMap.zero_apply]

theorem quaternionicEnd_scalar_smul_eq_zero {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (x : ℂ) (p q d : V) (term : Fin (1 + m) → V)
    (hResidual : ∀ j, j ≠ 0 → term j = (2 : ℂ) • p)
    (hFirst : term 0 = ((3 - (2 * x + 2 * (m : ℂ) + 3)) / 2) • p -
      (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d)
    (hSum : (∑ j, term j) = 0)
    (hCorrection : -((1 / 2 : ℂ) • q) - (1 / 2 : ℂ) • d =
      (if k = 0 then (3 / 2 : ℂ) else 0) • p) :
    (Complex.ofReal (if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)) - x) • p = 0 := by
  let residual := (Finset.univ : Finset (Fin (1 + m))).erase 0
  have hcard : residual.card = m := by
    dsimp only [residual]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hResSum : (∑ j ∈ residual, term j) = (2 * (m : ℂ)) • p := by
    calc
      _ = ∑ _j ∈ residual, (2 : ℂ) • p := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hResidual j (Finset.mem_erase.mp hj).1
      _ = _ := by
        rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  have htotal := Finset.sum_erase_add (Finset.univ : Finset (Fin (1 + m))) term
    (Finset.mem_univ 0)
  change (∑ j ∈ residual, term j) + term 0 = ∑ j, term j at htotal
  rw [hResSum, hFirst, hSum] at htotal
  let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
  have hκ : (κ : ℂ) = (m : ℂ) + (if k = 0 then (3 / 2 : ℂ) else 0) := by
    by_cases hk : k = 0 <;> simp [κ, hk]
  change ((κ : ℂ) - x) • p = 0
  rw [hκ, add_sub_right_comm, add_smul, ← hCorrection]
  calc
    _ = (2 * (m : ℂ)) • p + (((3 - (2 * x + 2 * (m : ℂ) + 3)) / 2) • p -
        (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d) := by module
    _ = 0 := htotal

theorem quaternionicEnd_residual_difference {V : Type} [AddCommGroup V] [Module ℂ V]
    (p a b : V) (he : a + -p = 0) (hf : b + p = 0) : a - b = (2 : ℂ) • p := by
  rw [eq_neg_of_add_eq_zero_left he, eq_neg_of_add_eq_zero_left hf]
  module

theorem quaternionicEnd_first_difference {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (p q d a b : V)
    (he : (2 : ℂ) • a + (-(p + p) + q) = 0)
    (hf : (2 : ℂ) • (b - (1 / 2 : ℂ) • (c • p)) + (p + -d) = 0) :
    a - b = ((3 - c) / 2) • p - (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d := by
  calc
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • a -
        (2 : ℂ) • (b - (1 / 2 : ℂ) • (c • p)) - c • p) := by module
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left he, eq_neg_of_add_eq_zero_left hf]
      module

theorem surjective_of_stable_range_of_irreducible {𝔩 V W : Type} [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule 𝔩 W] [LieModule ℂ 𝔩 W] [LieModule.IsIrreducible ℂ 𝔩 W]
    (e : V →ₗ[ℂ] W) (v : V) (hv : e v ≠ 0)
    (hs : ∀ X : 𝔩, ∀ w, ⁅X, e w⁆ ∈ e.range) : Function.Surjective e := by
  let N : LieSubmodule ℂ 𝔩 W :=
    { e.range with
      lie_mem := by
        rintro X _ ⟨w, rfl⟩
        exact hs X w }
  have ht : N = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun h ↦ hv (by
      have hm : e v ∈ N := ⟨v, rfl⟩
      simpa only [h, LieSubmodule.mem_bot] using hm)
  exact LinearMap.range_eq_top.mp (congrArg LieSubmodule.toSubmodule ht)

section TensorEvaluation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Evaluate a family of linear maps on pure tensors. -/
def tensorEvaluation (f : V →ₗ[ℂ] U →ₗ[ℂ] W) : U ⊗[ℂ] V →ₗ[ℂ] W :=
  TensorProduct.lift f.flip

/-- Equivariance on the first tensor factor follows from equivariance at each evaluation. -/
theorem tensorEvaluation_map_left (f : V →ₗ[ℂ] U →ₗ[ℂ] W)
    (L : U →ₗ[ℂ] U) (P : W →ₗ[ℂ] W)
    (h : ∀ u v, f v (L u) = P (f v u)) (w : U ⊗[ℂ] V) :
    tensorEvaluation f (TensorProduct.map L LinearMap.id w) =
      P (tensorEvaluation f w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => exact h u v

/-- Equivariance on the second tensor factor follows from equivariance at each evaluation. -/
theorem tensorEvaluation_map_right (f : V →ₗ[ℂ] U →ₗ[ℂ] W)
    (L : V →ₗ[ℂ] V) (P : W →ₗ[ℂ] W)
    (h : ∀ u v, f (L v) u = P (f v u)) (w : U ⊗[ℂ] V) :
    tensorEvaluation f (TensorProduct.map LinearMap.id L w) =
      P (tensorEvaluation f w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => exact h u v

end TensorEvaluation

end ClassicalFPP.SectionFive
