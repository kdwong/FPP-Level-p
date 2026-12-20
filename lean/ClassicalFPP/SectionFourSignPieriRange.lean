import ClassicalFPP.SectionFourSignPieriGraded
import ClassicalFPP.SectionFourSignFlagRange
import ClassicalFPP.ExteriorDirectSumDeterminant

/-! The contributing exterior monomials in the detecting compact type. -/

noncomputable section

open Module TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem append_prefix {A : Type*} {a b : ℕ} (hba : b ≤ a)
    (v : Fin 1 → A) (w : Fin a → A) (j : Fin (1 + b)) :
    Fin.append v w (Fin.castLE (Nat.add_le_add_left hba 1) j) =
      Fin.append v (fun k ↦ w (Fin.castLE hba k)) j := by
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
  · rw [show Fin.castLE (Nat.add_le_add_left hba 1) (Fin.castAdd b i) = Fin.castAdd a i
      from Fin.ext rfl, Fin.append_left, Fin.append_left]
  · rw [show Fin.castLE (Nat.add_le_add_left hba 1) (Fin.natAdd 1 k) =
      Fin.natAdd 1 (Fin.castLE hba k) from Fin.ext rfl, Fin.append_right, Fin.append_right]

private theorem append_comp_basis {A B : Type*} {k : ℕ}
    (g : A → B) (v : Fin 1 → A) (w : Fin k → A) :
    Fin.append (g ∘ v) (g ∘ w) = g ∘ Fin.append v w := by
  funext j
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

variable {n a b : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X]
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V₀" => Fin n → ℂ
local notation "E" => ((⋀[ℂ]^(1 + a) V₀) ⊗[ℂ] (⋀[ℂ]^(1 + b) V₀))

/-- Adding one unused coordinate to an ordered flag gives a Pieri value
in the compact subrepresentation containing the target highest tensor. -/
theorem gradedSignPieri_orderedFlag_mem_range
    (c : TauCeti.Comodule ℂ C X) (ha : 1 + a ≤ n) (hba : b ≤ a)
    (B : Basis (Fin n) ℂ V₀) (i : Fin a ↪ Fin n) (j : Fin n) (hj : j ∉ Set.range i)
    (f : X →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact =
      (centralNativeExteriorTensorDetInverse n (1 + a) (1 + b)).coact ∘ₗ f)
    (hf : centralExteriorHighestVector ha ⊗ₜ[ℂ]
      centralExteriorHighestVector ((Nat.add_le_add_left hba 1).trans ha) ∈ f.range) :
    let u := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B j)
    let x := exteriorPower.ιMulti ℂ a (fun k ↦ B (i k))
    let y := exteriorPower.ιMulti ℂ b (fun k ↦ B (i (Fin.castLE hba k)))
    gradedSignPieri V₀ a b ((u ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) ∈ f.range := by
  intro u x y
  let J : Fin 1 → Fin n := fun _ ↦ j
  let I : Fin (1 + a) ↪ Fin n :=
    ⟨Fin.append J i, Fin.append_injective_iff.mpr
      ⟨Function.injective_of_subsingleton _, i.injective, fun _ k hk ↦ hj ⟨k, hk.symm⟩⟩⟩
  have h := exteriorTensorDetInverse_orderedFlag_mem_range c ha (Nat.add_le_add_left hba 1) B I f hcol hf
  have hx : wedgeProduct u x = exteriorPower.ιMulti ℂ (1 + a) (fun k ↦ B (I k)) := by
    change wedgeProduct (exteriorPower.ιMulti ℂ 1 (B ∘ J))
      (exteriorPower.ιMulti ℂ a (B ∘ i)) = _
    rw [wedgeProduct_ιMulti, append_comp_basis]
    rfl
  have hy : wedgeProduct u y = exteriorPower.ιMulti ℂ (1 + b)
      (fun k ↦ B (I (Fin.castLE (Nat.add_le_add_left hba 1) k))) := by
    change wedgeProduct (exteriorPower.ιMulti ℂ 1 (B ∘ J))
      (exteriorPower.ιMulti ℂ b (B ∘ fun k ↦ i (Fin.castLE hba k))) = _
    rw [wedgeProduct_ιMulti, append_comp_basis]
    apply congrArg (exteriorPower.ιMulti ℂ (1 + b))
    funext k
    exact congrArg B (append_prefix hba J i k).symm
  rw [gradedSignPieri_tmul, ← two_smul ℂ, hx, hy]
  exact Submodule.smul_mem f.range (2 : ℂ) h

/-- The sum over the moving coordinates lies in the detecting compact
type. A coordinate already present in the larger flag gives a zero summand. -/
theorem gradedSignPieri_orderedFlag_sum_mem_range
    (c : TauCeti.Comodule ℂ C X) (ha : 1 + a ≤ n) (hba : b ≤ a)
    (B : Basis (Fin n) ℂ V₀) (i : Fin a ↪ Fin n) (D : Finset (Fin n))
    (f : X →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact =
      (centralNativeExteriorTensorDetInverse n (1 + a) (1 + b)).coact ∘ₗ f)
    (hf : centralExteriorHighestVector ha ⊗ₜ[ℂ]
      centralExteriorHighestVector ((Nat.add_le_add_left hba 1).trans ha) ∈ f.range) :
    let u (j : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B j)
    let x := exteriorPower.ιMulti ℂ a (fun k ↦ B (i k))
    let y := exteriorPower.ιMulti ℂ b (fun k ↦ B (i (Fin.castLE hba k)))
    gradedSignPieri V₀ a b (∑ j ∈ D, ((u j ⊗ₜ[ℂ] u j) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) ∈ f.range := by
  intro u x y
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ∈ Set.range i
  · obtain ⟨l, hl⟩ := hj
    have hw : wedgeProduct (u j) x = 0 := by
      change wedgeProduct (exteriorPower.ιMulti ℂ 1 (fun _ ↦ B j))
        (exteriorPower.ιMulti ℂ a (fun k ↦ B (i k))) = 0
      rw [wedgeProduct_ιMulti]
      apply (exteriorPower.ιMulti ℂ (1 + a)).map_eq_zero_of_eq
        (i := Fin.castAdd a (0 : Fin 1)) (j := Fin.natAdd 1 l)
      · simp only [Fin.append_left, Fin.append_right, hl]
      · intro h
        have he := congrArg Fin.val h
        change 0 = 1 + l.val at he
        omega
    rw [gradedSignPieri_tmul, hw, TensorProduct.zero_tmul, add_zero]
    exact Submodule.zero_mem f.range
  · exact gradedSignPieri_orderedFlag_mem_range c ha hba B i j hj f hcol hf

end ClassicalFPP.SectionFour
