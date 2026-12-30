import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! Selection of a summand at one parameter and retention of its
lowest compact types in positive Langlands quotients. -/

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

variable {X Y W : Representations.{0} P.pairCoordinates}
    {D : CompactWeightData P} {a : X ⟶ W} {δ : CompactType A₀}

/-- Every irreducible quotient is admissible, by comparison with
the image of the positive integral. -/
theorem PositiveLanglandsImage.quotient_admissible (ha : PositiveLanglandsImage D a)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q)) (hY : Y.IsIrreducible) :
    HasFiniteMultiplicities Y.coaction := by
  obtain ⟨e, _⟩ := exists_quotientIso_of_ker_eq (intertwinerToImage a) q
    (intertwinerToImage_surjective a) hq ((ker_intertwinerToImage a).trans (ha.uniqueKernel q hq hY))
  let _ := (intertwinerImage a).coaction
  let _ := Y.coaction
  let l := toComoduleHom (morphism_intertwines e.hom)
  let r := toComoduleHom (morphism_intertwines e.inv)
  intro n τ hτ
  let _ := τ
  let _ := ha.admissible n τ hτ
  apply Module.Finite.of_surjective (RationalComodule.postcompose l)
  intro f
  refine ⟨RationalComodule.postcompose r f, ?_⟩
  apply Hom.ext
  intro x
  exact LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) (f x)

variable {I : Type} [Fintype I] {U : I → Representations.{0} P.pairCoordinates}
    (b : Bicone U) (hb : b.IsBilimit) (e : X ≅ b.pt)

include hb in
/-- On at least one summand the given irreducible quotient map
is surjective. -/
theorem exists_summand_surjection (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hY : Y.IsIrreducible) :
    ∃ i, Function.Surjective (linearMap (b.ι i ≫ e.inv ≫ q)) := by
  classical
  have hn : e.inv ≫ q ≠ 0 := by
    intro h
    let _ := hY.1
    obtain ⟨y, hy⟩ := exists_ne (0 : Y.V)
    obtain ⟨x, rfl⟩ := hq y
    have hz : q = 0 := by
      calc
        q = e.hom ≫ e.inv ≫ q := by simp
        _ = 0 := by rw [h, comp_zero]
    exact hy (by rw [hz, linearMap_zero, LinearMap.zero_apply])
  have hs : e.inv ≫ q = ∑ i, b.π i ≫ b.ι i ≫ e.inv ≫ q := by
    conv_lhs => rw [← Category.id_comp (e.inv ≫ q), ← IsBilimit.total hb]
    rw [Preadditive.sum_comp]
    simp only [Category.assoc]
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ q ≠ 0 := by
    by_contra! h
    exact hn (hs.trans (by simp only [h, comp_zero, Finset.sum_const_zero]))
  exact ⟨i, surjective_of_nonzero_of_irreducible _ hY hi⟩

include hb in
/-- A lowest type of an irreducible quotient is lowest on a
summand through which this quotient is obtained. -/
theorem initial_lowest_summand_of_quotient
    (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (a : X ⟶ W) (ha : ∀ i, PositiveLanglandsImage D (b.ι i ≫ e.inv ≫ a))
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q)) (hY : Y.IsIrreducible)
    (hδ : D.IsLowest Y.coaction δ) :
    HasFiniteMultiplicities Y.coaction ∧ ∃ i, D.IsLowest (U i).coaction δ := by
  obtain ⟨i, hi⟩ := exists_summand_surjection b hb e q hq hY
  exact ⟨(ha i).quotient_admissible _ hi hY, i,
    (ha i).sourceLowest_of_quotient _ hi hY hred δ hδ⟩

/-- A lowest type which occurs in a quotient is lowest in that
quotient. Every competing compact type lifts by complete
reducibility. -/
theorem lowest_of_surjection (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hδ : D.IsLowest X.coaction δ) (hocc : δ.Occurs Y.coaction) : D.IsLowest Y.coaction δ := by
  obtain ⟨_, μ, hμ, hmin⟩ := hδ
  refine ⟨hocc, μ, hμ, fun γ ν hγ hν ↦ hmin γ ν ?_ hν⟩
  let _ := γ.action
  let _ := X.coaction
  let _ := Y.coaction
  obtain ⟨g, hg⟩ := hγ
  obtain ⟨f, hf⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q)) hq g
  refine ⟨f, fun hz ↦ hg ?_⟩
  apply LinearMap.ext
  intro y
  have he := DFunLike.congr_fun hf y
  change linearMap q (f.toLinearMap y) = g.toLinearMap y at he
  exact he.symm.trans (by rw [hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])

omit [Fintype I] in
/-- The quotient on the entire direct sum obtained by projecting
to the given summand and taking the positive image there. -/
theorem quotient_on_lowest_summand (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (i : I) (a : X ⟶ W)
    (ha : PositiveLanglandsImage D (b.ι i ≫ e.inv ≫ a))
    (hδ : D.IsLowest (U i).coaction δ) :
    ∃ (Q : Representations.{0} P.pairCoordinates) (q : X ⟶ Q),
      Function.Surjective (linearMap q) ∧ Q.IsIrreducible ∧
      HasFiniteMultiplicities Q.coaction ∧ D.IsLowest Q.coaction δ := by
  let t := b.ι i ≫ e.inv ≫ a
  refine ⟨intertwinerImage t, e.hom ≫ b.π i ≫ intertwinerToImage t, ?_, ha.irreducible,
    ha.admissible, lowest_of_surjection hred (intertwinerToImage t)
      (intertwinerToImage_surjective t) hδ (ha.retainsLowest δ hδ)⟩
  intro y
  obtain ⟨x, rfl⟩ := intertwinerToImage_surjective t y
  refine ⟨linearMap (b.ι i ≫ e.inv) x, ?_⟩
  have h : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i ≫ intertwinerToImage t = intertwinerToImage t := by
    simp
  exact LinearMap.congr_fun (congrArg linearMap h) x


include hb e in
/-- A lowest type of a finite direct sum occurs in a summand
and is then lowest in that summand. -/
theorem initial_lowest_summand
    (hred : RationalComodule.IsLinearlyReductive.{0} A) (hδ : D.IsLowest X.coaction δ) :
    ∃ i, D.IsLowest (U i).coaction δ := by
  classical
  let _ := X.coaction
  let _ := δ.action
  obtain ⟨f, hf⟩ := hδ.1
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let φ : (b.pt ⟶ b.pt) →+ b.pt.V :=
    { toFun := fun T ↦ linearMap T (linearMap e.hom (f u))
      map_zero' := by rw [linearMap_zero, LinearMap.zero_apply]
      map_add' := fun T S ↦ by rw [linearMap_add, LinearMap.add_apply] }
  have hs : ∑ i, φ (b.π i ≫ b.ι i) = linearMap e.hom (f u) := by
    rw [← map_sum, IsBilimit.total hb]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, linearMap (e.hom ≫ b.π i) (f u) ≠ 0 := by
    by_contra! h
    have hz (i : I) : φ (b.π i ≫ b.ι i) = 0 := by
      change linearMap (b.ι i) (linearMap (e.hom ≫ b.π i) (f u)) = 0
      rw [h, map_zero]
    simp only [hz, Finset.sum_const_zero] at hs
    apply hu
    have he : linearMap e.inv (linearMap e.hom (f u)) = f u :=
      LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) (f u)
    exact he.symm.trans (by rw [← hs, map_zero])
  have hp : Function.Surjective (linearMap (e.hom ≫ b.π i)) := by
    intro y
    refine ⟨linearMap (b.ι i ≫ e.inv) y, ?_⟩
    have he : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (U i) := by simp
    exact LinearMap.congr_fun (congrArg linearMap he) y
  let _ := (U i).coaction
  let l := toComoduleHom (morphism_intertwines (e.hom ≫ b.π i))
  refine ⟨i, lowest_of_surjection hred _ hp hδ ⟨l.comp f, ?_⟩⟩
  exact fun hz ↦ hi (LinearMap.congr_fun hz u)

end ClassicalFPP.SectionThree
