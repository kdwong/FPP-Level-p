import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrationByMinors
import AlgebraicFPP.SymplecticFundamentalCoordinates
import ClassicalFPP.SectionFiveMinusculePositiveMatrices

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFive
attribute [local instance] isKilling_sp
set_option maxHeartbeats 560000

variable {n : ℕ}

local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "𝔰" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]


/-- For the standard symplectic Borel the first columns generate
an invariant flag. Its determinant lines realize the column weights. -/
theorem occursOn_symplectic_column (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔰)
    (c : TauCeti.Comodule ℂ B (Fin (n + 1) ⊕ Fin (n + 1) → ℂ))
    (hd : letI := c
          ∀ D, minusculeDefiningLieHom (j D) = lieAction _ D)
    (H : 𝔥) (hp : minusculePositiveAlgebra n = positiveRootSubalgebra 𝔥 H)
    (a : Fin (n+1)) : OccursOn j 𝔥 H
      (minusculeRowWeight (fun i ↦ if i ≤ a then 1 else 0)) := by
  let ι := {i : Fin (n+1) // i ≤ a}
  let e : ι ↪ Fin (n+1) ⊕ Fin (n+1) :=
    ⟨fun i ↦ Sum.inl i.val,fun _ _ he ↦ Subtype.ext (Sum.inl.inj he)⟩
  apply occursOn_of_minor j 𝔥 H e minusculeDefiningLieHom c hd
    (fun x ↦ x.val) (fun _ ↦ rfl)
  · intro t u hu b
    exact (minusculeCartan_mem_iff _).mp t.property (show u ≠ e b from
      fun he ↦ hu ⟨b,he.symm⟩)
  · intro X u hu b
    obtain ⟨hl,hupp⟩ := minusculePositiveAlgebra_blocks n (show X.val ∈ minusculePositiveAlgebra n from
      by rw [hp]; exact X.property)
    cases u with
    | inl i =>
      have ha : ¬ i ≤ a := fun hi ↦ hu ⟨⟨i,hi⟩,rfl⟩
      exact (SectionFour.matrixUpperStrictLie_mem_iff _ _).mp hupp i b.val
        (b.property.trans (le_of_not_ge ha))
    | inr i =>
      exact congrArg (fun M ↦ M i b.val) hl
  · intro t
    simp only [minusculeRowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      ite_mul,zero_mul,one_mul]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun i : Fin (n+1) ↦ i ≤ a)
      (Finset.univ.filter (fun i ↦ i ≤ a)) (fun i ↦ by simp)
      (fun i ↦ minusculeCartanCoordinate i t)).symm
  · intro X b
    have hX : X.val ∈ minusculePositiveAlgebra n := hp.symm ▸ X.property
    exact (SectionFour.matrixUpperStrictLie_mem_iff _ _).mp
      (minusculePositiveAlgebra_blocks n hX).2 b.val b.val le_rfl

end InvariantDifferentials
end ABPTV
end ClassicalFPP
