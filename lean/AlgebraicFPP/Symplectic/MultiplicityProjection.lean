import ClassicalFPP.SelectedTemperedProjection

/-! A prescribed quotient of a module containing a split summand. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀


open Representations
set_option maxHeartbeats 620000

variable {X Y U W : Representations.{0} P.pairCoordinates}

/-- A compact type of a quotient occurs already in the source. -/
theorem compactType_lifts (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (δ : CompactType A₀) (hδ : δ.Occurs Y.coaction) : δ.Occurs X.coaction := by
  let _ := δ.action
  let _ := X.coaction
  let _ := Y.coaction
  obtain ⟨g, hg⟩ := hδ
  obtain ⟨f, hf⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q)) hq g
  refine ⟨f, fun hz ↦ hg ?_⟩
  apply LinearMap.ext
  intro y
  have he := DFunLike.congr_fun hf y
  change linearMap q (f.toLinearMap y) = g.toLinearMap y at he
  exact he.symm.trans (by rw [hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])

/-- If a split summand contains a compact type of multiplicity one,
every morphism to a simple module containing this type is determined
by its restriction to that summand. -/
theorem zero_of_zero_on_summand
    (i : U ⟶ X) (r : X ⟶ U) (hir : i ≫ r = 𝟙 U)
    (hY : Y.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (δ : CompactType A₀) (hδ : δ.Occurs Y.coaction) (hu : δ.Occurs U.coaction)
    (hm : letI := δ.action; letI := X.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1)
    (q : X ⟶ Y) (hq : i ≫ q = 0) : q = 0 := by
  classical
  by_contra hn
  let _ := δ.action
  let _ := U.coaction
  let _ := X.coaction
  let _ := Y.coaction
  let _ : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) X.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a, ha⟩ := hu
  let a₀ := (toComoduleHom (morphism_intertwines i)).comp a
  have ha₀ : a₀ ≠ 0 := by
    intro hz
    apply ha
    apply LinearMap.ext
    intro x
    have he : linearMap r (a₀ x) = a x := LinearMap.congr_fun (congrArg linearMap hir) (a x)
    exact he.symm.trans (by rw [hz, Hom.zero_apply, map_zero, LinearMap.zero_apply])
  obtain ⟨g, hg⟩ := hδ
  obtain ⟨f, hf⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q)) (surjective_of_nonzero_of_irreducible q hY hn) g
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' a₀ ha₀).mp hm f
  apply hg
  apply LinearMap.ext
  intro x
  have he := DFunLike.congr_fun hf x
  change linearMap q (f x) = g x at he
  rw [← hz] at he
  change linearMap q (z • linearMap i (a x)) = g.toLinearMap x at he
  rw [map_smul, show linearMap q (linearMap i (a x)) = linearMap (i ≫ q) (a x) from rfl,
    hq, linearMap_zero, LinearMap.zero_apply, smul_zero] at he
  exact he.symm

/-- Project onto a split summand containing the prescribed type.
The resulting long intertwiner and the prescribed quotient have
the same kernel. -/
theorem projected_kernel_of_occurrence
    (D : CompactWeightData P) (i : U ⟶ X) (r : X ⟶ U) (hir : i ≫ r = 𝟙 U)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hY : Y.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (δ : CompactType A₀) (hδ : δ.Occurs Y.coaction) (hu : δ.Occurs U.coaction)
    (hm : letI := δ.action; letI := X.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1)
    (a : X ⟶ W) (ha : PositiveLanglandsImage D (i ≫ a)) :
    let p := r ≫ i
    p ≫ q = q ∧ p ≫ a ≠ 0 ∧ (linearMap (p ≫ a)).ker = (linearMap q).ker := by
  let p := r ≫ i
  have hp : p ≫ q = q := by
    apply sub_eq_zero.mp
    apply zero_of_zero_on_summand i r hir hY hred δ hδ hu hm
    simp [p, Preadditive.comp_sub, reassoc_of% hir]
  have hs : Function.Surjective (linearMap (i ≫ q)) := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨linearMap r x, LinearMap.congr_fun (congrArg linearMap hp) x⟩
  have hk := ha.uniqueKernel _ hs hY
  have he : (linearMap (p ≫ a)).ker = (linearMap q).ker := by
    conv_rhs => rw [← hp]
    change ((linearMap (i ≫ a)).comp (linearMap r)).ker =
      ((linearMap (i ≫ q)).comp (linearMap r)).ker
    rw [LinearMap.ker_comp, LinearMap.ker_comp, hk]
  exact ⟨hp, nonzero_of_same_kernel q hq hY _ he, he⟩

end ClassicalFPP.SectionThree
