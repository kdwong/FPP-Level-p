import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.ProductCoordinateTangent
import SharedGK.Modules.Basic

/-! Invariant derivations detect dominance of a morphism into a connected algebraic group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Langlands.AlgebraicGeometry
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

theorem coordinate_derivation (r : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : A) :
    r ((coordinateTangentMap r D).val x) = D.val (r x) := by
  have he : coordinateTangentMap r D = hopfTangentRestriction r D := by
    apply tangentFunctional_injective
    rw [coordinateTangentMap_functional]
    exact LinearMap.ext fun a ↦ (hopfTangentRestriction_apply r D a).symm
  rw [he,hopfTangentRestriction_derivation]

theorem injective_of_surjective_differential
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hA : AlgebraicPointsSeparate A) (ha : ∀ x : A, x*x = x → x = 0 ∨ x = 1)
    (r : A →ₐc[ℂ] B) (hr : Function.Surjective (coordinateTangentMap r)) :
    Function.Injective r := by
  let I := RingHom.ker r.toAlgHom.toRingHom
  have hi : I ≤ hopfAugmentationIdeal ℂ A := by
    intro a h
    change r a = 0 at h
    change Coalgebra.counit (R := ℂ) a = 0
    rw [← CoalgHomClass.counit_comp_apply r a,h,map_zero]
  have hs (D : AlgebraicGroupLieAlgebra ℂ A) (a : A) (h : a ∈ I) : D.val a ∈ I := by
    obtain ⟨d,rfl⟩ := hr D
    change r a = 0 at h
    change r ((coordinateTangentMap r d).val a) = 0
    rw [coordinate_derivation,h,map_zero]
  have hzero := invariantDerivationStableIdeal_eq_bot_of_connected hA ha I hi hs
  exact (RingHom.injective_iff_ker_eq_bot r.toAlgHom.toRingHom).mpr hzero

theorem zero_of_invariant_derivations
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hA : AlgebraicPointsSeparate A) (ha : ∀ x : A, x*x = x → x = 0 ∨ x = 1)
    {ι : Type} (f : ι → A) (hf : ∀ i, Coalgebra.counit (R := ℂ) (f i) = 0)
    (hd : ∀ (D : AlgebraicGroupLieAlgebra ℂ A) i, D.val (f i) ∈ Set.range f)
    (i : ι) : f i = 0 := by
  let I := Ideal.span (Set.range f)
  have hi : I ≤ hopfAugmentationIdeal ℂ A := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hf j
  have hs (D : AlgebraicGroupLieAlgebra ℂ A) (a : A) (h : a ∈ I) : D.val a ∈ I := by
    change a ∈ Submodule.span A (Set.range f) at h
    induction h using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      exact Ideal.subset_span (hd D j)
    | zero => rw [map_zero]; exact I.zero_mem
    | add b c _ _ hb hc => rw [map_add]; exact I.add_mem hb hc
    | smul c b hb ih =>
      rw [smul_eq_mul,D.val.leibniz]
      exact I.add_mem (I.smul_mem c ih) (by
        rw [smul_eq_mul,mul_comm]
        exact I.mul_mem_left _ hb)
  have h := invariantDerivationStableIdeal_eq_bot_of_connected hA ha I hi hs
  have hm : f i ∈ I := Ideal.subset_span ⟨i,rfl⟩
  simpa only [h,Ideal.mem_bot] using hm

end ClassicalFPP.CompactFactor
