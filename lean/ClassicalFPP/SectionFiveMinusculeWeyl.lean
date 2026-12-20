import ClassicalFPP.SectionFiveMinusculeCoroots
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn

/-! The actual symplectic Weyl group separates dominant compact rows. -/

noncomputable section
open LieAlgebra LieModule
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "𝔥" => minusculeCartan (I := I)
local notation "P" => IsKilling.rootSystem 𝔥

def minusculeWeightCoordinates (χ : Module.Dual ℂ 𝔥) (i : I) : ℂ :=
  χ (minusculeDiagonal (Pi.single i 1))

@[simp] theorem minusculeWeightCoordinates_row (a : I → ℂ) (i : I) :
    minusculeWeightCoordinates (minusculeRowWeight a) i = a i := by
  simp [minusculeWeightCoordinates, minusculeRowWeight_diagonal, Pi.single_apply, mul_ite, eq_comm]

private theorem minusculeDiagonal_sub (a b : I → ℂ) :
    minusculeDiagonal (a - b) = minusculeDiagonal a - minusculeDiagonal b := by
  apply minusculeCartanEquiv.injective
  ext i
  change minusculeCartanCoordinate i (minusculeDiagonal (a - b)) =
    minusculeCartanCoordinate i (minusculeDiagonal a - minusculeDiagonal b)
  simp only [map_sub, minusculeCartanCoordinate_diagonal, Pi.sub_apply]

theorem minuscule_reflection_difference_coordinates (α : (𝔥).root) (i j : I) (hij : i ≠ j)
    (hα : ∀ H : 𝔥, α.1 H = minusculeCartanCoordinate i H - minusculeCartanCoordinate j H)
    (χ : Module.Dual ℂ 𝔥) (k : I) :
    minusculeWeightCoordinates ((P).reflection α χ) k =
      minusculeWeightCoordinates χ (Equiv.swap i j k) := by
  change χ (minusculeDiagonal (Pi.single k 1)) - χ (IsKilling.coroot α.1) *
    α.1 (minusculeDiagonal (Pi.single k 1)) = _
  rw [minusculeDifference_coroot α i j hij hα, minusculeDiagonal_sub, map_sub, hα,
    minusculeCartanCoordinate_diagonal, minusculeCartanCoordinate_diagonal]
  by_cases hk : k = i <;> by_cases hl : k = j <;>
    simp_all [minusculeWeightCoordinates, minusculeCartanCoordinate_diagonal,
      Pi.single_apply, Equiv.swap_apply_def] <;> ring

theorem minuscule_reflection_long_coordinates (α : (𝔥).root) (i : I)
    (hα : ∀ H : 𝔥, α.1 H = 2 * minusculeCartanCoordinate i H)
    (χ : Module.Dual ℂ 𝔥) (k : I) :
    minusculeWeightCoordinates ((P).reflection α χ) k =
      if k = i then -minusculeWeightCoordinates χ k else minusculeWeightCoordinates χ k := by
  change χ (minusculeDiagonal (Pi.single k 1)) - χ (IsKilling.coroot α.1) *
    α.1 (minusculeDiagonal (Pi.single k 1)) = _
  rw [minusculeLong_coroot α i hα, hα, minusculeCartanCoordinate_diagonal]
  by_cases hk : k = i <;> simp_all [minusculeWeightCoordinates, Pi.single_apply] <;> ring

def minusculeWeightSquares (χ : Module.Dual ℂ 𝔥) : Multiset ℂ :=
  Finset.univ.val.map fun i ↦ (minusculeWeightCoordinates χ i) ^ 2

theorem minusculeWeightSquares_difference (α : (𝔥).root) (i j : I) (hij : i ≠ j)
    (hα : ∀ H : 𝔥, α.1 H = minusculeCartanCoordinate i H - minusculeCartanCoordinate j H)
    (χ : Module.Dual ℂ 𝔥) :
    minusculeWeightSquares ((P).reflection α χ) = minusculeWeightSquares χ := by
  unfold minusculeWeightSquares
  simp_rw [minuscule_reflection_difference_coordinates α i j hij hα]
  change Multiset.map ((fun k ↦ minusculeWeightCoordinates χ k ^ 2) ∘ Equiv.swap i j)
    Finset.univ.val = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem minusculeWeightSquares_long (α : (𝔥).root) (i : I)
    (hα : ∀ H : 𝔥, α.1 H = 2 * minusculeCartanCoordinate i H)
    (χ : Module.Dual ℂ 𝔥) :
    minusculeWeightSquares ((P).reflection α χ) = minusculeWeightSquares χ := by
  unfold minusculeWeightSquares
  congr 1
  funext k
  rw [minuscule_reflection_long_coordinates α i hα]
  split_ifs <;> simp

variable {n : ℕ}

theorem minusculeWeightSquares_weyl
    (b : (IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))).Base)
    (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (IsKilling.rootSystem _).root i = minusculeSimpleWeight (s i))
    (w : (IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))).weylGroup)
    (χ : Module.Dual ℂ (minusculeCartan (I := Fin (n + 1)))) :
    minusculeWeightSquares (RootPairing.Equiv.weightEquiv _ _ w.1 χ) =
      minusculeWeightSquares χ := by
  classical
  let Q := IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))
  have hs (i : b.support) (ψ : Module.Dual ℂ (minusculeCartan (I := Fin (n + 1)))) :
      minusculeWeightSquares (Q.reflection i.val ψ) = minusculeWeightSquares ψ := by
    by_cases hi : (s i).val < n
    · let j : Fin n := ⟨(s i).val, hi⟩
      have hsi : s i = j.castSucc := Fin.ext rfl
      apply minusculeWeightSquares_difference i.val j.castSucc j.succ (ne_of_lt j.castSucc_lt_succ)
      intro H
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, show j.val + 1 < n + 1 by omega,
        Fin.orderSucc_castSucc] using hh
    · have hsi : s i = Fin.last n := Fin.ext (by
        simp only [Fin.val_last]
        have := (s i).isLt
        omega)
      apply minusculeWeightSquares_long i.val (Fin.last n)
      intro H
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, LinearMap.smul_apply, smul_eq_mul] using hh
  obtain ⟨xs, rfl⟩ := TauCeti.exists_wordProd_eq Q b w
  induction xs generalizing χ with
  | nil => rfl
  | cons i xs ih =>
    change minusculeWeightSquares (Q.reflection i.val
      (RootPairing.Equiv.weightEquiv _ _ (TauCeti.wordProd Q b xs).1 χ)) = _
    exact (hs i _).trans (ih _)

theorem minuscule_dominant_weyl_eq (μ ν : Weight (n + 1)) (hμ : Antitone μ) (hν : Antitone ν)
    (w : (IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))).weylGroup)
    (h : minusculeRowWeight (fun i ↦ (μ i : ℂ)) =
      RootPairing.Equiv.weightEquiv _ _ w.1 (minusculeRowWeight (fun i ↦ (ν i : ℂ)))) : μ = ν := by
  classical
  obtain ⟨b, s, _, hcoord⟩ := exists_minusculeBase (r := n + 1)
  have hm := minusculeWeightSquares_weyl b s hcoord w (minusculeRowWeight fun i ↦ (ν i : ℂ))
  rw [← h] at hm
  simp only [minusculeWeightSquares, minusculeWeightCoordinates_row] at hm
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℂ) ^ 2) := by
    intro a b hab
    dsimp only at hab
    have he : a ^ 2 = b ^ 2 := by exact_mod_cast hab
    nlinarith
  have hp : Finset.univ.val.map μ = Finset.univ.val.map ν :=
    Multiset.map_injective hinj (by simpa only [Multiset.map_map, Function.comp_def] using hm)
  rw [Fin.univ_val_map, Fin.univ_val_map] at hp
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hμ hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hν hij.le) (Multiset.coe_eq_coe.mp hp)

end ClassicalFPP.SectionFive
