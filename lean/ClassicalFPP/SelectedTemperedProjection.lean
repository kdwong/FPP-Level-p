import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! Projection onto the summand selected by a prescribed quotient. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- A nonzero quotient cannot have the same kernel as the zero
map. The target of the comparison need not be irreducible. -/
theorem nonzero_of_same_kernel
    {X Y W : Representations.{0} P.pairCoordinates}
    (q : X ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (hy : Y.IsIrreducible) (a : X ⟶ W)
    (he : (Representations.linearMap a).ker = (Representations.linearMap q).ker) : a ≠ 0 := by
  let : Nontrivial Y.V := hy.1
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.V)
  obtain ⟨x, rfl⟩ := hq y
  intro ha
  apply hy
  rw [← LinearMap.mem_ker, ← he, ha, Representations.linearMap_zero]
  exact LinearMap.mem_ker.mpr rfl

/-- An irreducible quotient containing a compact type of multiplicity
one determines a unique summand. The projection followed by the
full long intertwiner has exactly the kernel of the given quotient.
The type is only required to occur in the quotient. -/
theorem selected_projection_kernel
    (D : CompactWeightData P)
    {I : Type} [Fintype I] {U : I → Representations.{0} P.pairCoordinates}
    (b : Bicone U) (hb : b.IsBilimit)
    {X Y W : Representations.{0} P.pairCoordinates} (e : X ≅ b.pt)
    (q : X ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (hY : Y.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (δ : CompactType A₀) (hδ : δ.Occurs Y.coaction)
    (hm : letI := δ.action; letI := X.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1)
    (a : X ⟶ W) (ha : ∀ i, PositiveLanglandsImage D (b.ι i ≫ e.inv ≫ a)) :
    ∃ i : I, δ.Occurs (U i).coaction ∧
      (∀ j, δ.Occurs (U j).coaction → j = i) ∧
      let p := e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
      p ≫ q = q ∧ p ≫ a ≠ 0 ∧
      (Representations.linearMap (p ≫ a)).ker = (Representations.linearMap q).ker := by
  let q' := e.inv ≫ q
  have hq' : Function.Surjective (Representations.linearMap q') := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    refine ⟨Representations.linearMap e.hom x, ?_⟩
    exact congrArg (Representations.linearMap q)
      (LinearMap.congr_fun (congrArg Representations.linearMap e.hom_inv_id) x)
  have hm' := (Representations.compactMultiplicity_finrank_eq_of_iso δ e).symm.trans hm
  obtain ⟨i, hi, huniq, hs, hproj⟩ := Representations.prescribedQuotient_selects_summand b hb q'
    hq' hY hred δ hδ hm'
  have hk := (ha i).uniqueKernel _ hs hY
  let p := e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hp : p ≫ q = q := by
    simp only [p, Category.assoc]
    rw [show b.π i ≫ b.ι i ≫ e.inv ≫ q = e.inv ≫ q from hproj, Iso.hom_inv_id_assoc]
  have he : (Representations.linearMap (p ≫ a)).ker = (Representations.linearMap q).ker := by
    conv_rhs => rw [← hp]
    simp only [p, Category.assoc]
    let f := e.hom ≫ b.π i
    change ((Representations.linearMap (b.ι i ≫ e.inv ≫ a)).comp (Representations.linearMap f)).ker =
      ((Representations.linearMap (b.ι i ≫ q')).comp (Representations.linearMap f)).ker
    rw [LinearMap.ker_comp, LinearMap.ker_comp, hk]
  exact ⟨i, hi, huniq, hp, nonzero_of_same_kernel q hq hY _ he, he⟩

end ClassicalFPP.SectionThree
