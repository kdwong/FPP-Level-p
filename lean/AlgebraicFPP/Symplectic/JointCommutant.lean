import AlgebraicFPP.Symplectic.SimpleEigenvalue

/-! Separation of irreducible summands by generators of the commutant. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation]
    {M X Y : Representations.{u} P}

variable {ι : Type v} (D : ι → (M ⟶ M))

/-- Generation of the algebra of intertwining endomorphisms. -/
def GeneratesCommutant : Prop :=
  ∀ f : M ⟶ M, linearMap f ∈ Algebra.adjoin ℂ (Set.range fun j ↦ linearMap (D j))

private theorem common_scalars (i : X ⟶ M) (j : Y ⟶ M)
    (he : ∀ k, ∃ c : ℂ, (∀ x, linearMap (D k) (linearMap i x) = c • linearMap i x) ∧
      ∀ y, linearMap (D k) (linearMap j y) = c • linearMap j y)
    {T : Module.End ℂ M.V}
    (hT : T ∈ Algebra.adjoin ℂ (Set.range fun k ↦ linearMap (D k))) :
    ∃ c : ℂ, (∀ x, T (linearMap i x) = c • linearMap i x) ∧
      ∀ y, T (linearMap j y) = c • linearMap j y := by
  induction hT using Algebra.adjoin_induction with
  | mem T h =>
    obtain ⟨k,rfl⟩ := h
    exact he k
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨r,fun _ ↦ rfl,fun _ ↦ rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hx,hy⟩ := ha
    obtain ⟨d,kx,ky⟩ := hb
    refine ⟨c+d,?_,?_⟩
    · intro x
      rw [LinearMap.add_apply,hx,kx,add_smul]
    intro y
    rw [LinearMap.add_apply,hy,ky,add_smul]
  | mul a b _ _ ha hb =>
    obtain ⟨c,hx,hy⟩ := ha
    obtain ⟨d,kx,ky⟩ := hb
    refine ⟨d*c,?_,?_⟩
    · intro x
      rw [Module.End.mul_apply,kx,map_smul,hx,smul_smul]
    intro y
    rw [Module.End.mul_apply,ky,map_smul,hy,smul_smul]

/-- Equality of the joint characters forces the projection onto the
second summand to act as the identity also on the first. -/
theorem GeneratesCommutant.iso_of_common_character
    (h : GeneratesCommutant D) (i : X ⟶ M) (j : Y ⟶ M) (q : M ⟶ Y)
    (hi : Function.Injective (linearMap i)) (hj : j ≫ q = 𝟙 Y)
    (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (he : ∀ k, ∃ c : ℂ, (∀ x, linearMap (D k) (linearMap i x) = c • linearMap i x) ∧
      ∀ y, linearMap (D k) (linearMap j y) = c • linearMap j y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨c,hc,hd⟩ := common_scalars D i j he (h (q ≫ j))
  have hj' (y) : linearMap q (linearMap j y) = y :=
    LinearMap.congr_fun (congrArg linearMap hj) y
  let _ := hy.1
  obtain ⟨y,hy₀⟩ := exists_ne (0 : Y.V)
  have hjy : linearMap j y ≠ 0 := by
    intro hz
    exact hy₀ ((hj' y).symm.trans (by rw [hz,map_zero]))
  have hc₁ : c = 1 := by
    apply smul_left_injective ℂ hjy
    change c • linearMap j y = (1 : ℂ) • linearMap j y
    rw [← hd,one_smul,linearMap_comp,LinearMap.comp_apply,hj']
  let _ := hx.1
  obtain ⟨x,hx₀⟩ := exists_ne (0 : X.V)
  refine ⟨SectionThree.irreduciblePairComparisonIso hx hy (i ≫ q) ?_⟩
  intro hz
  have h₀ : linearMap q (linearMap i x) = 0 :=
    LinearMap.congr_fun (congrArg linearMap hz) x
  specialize hc x
  rw [linearMap_comp, LinearMap.comp_apply,h₀,map_zero,hc₁,one_smul] at hc
  exact hx₀ (hi (hc.symm.trans (map_zero _).symm))

end ClassicalFPP.Representations
