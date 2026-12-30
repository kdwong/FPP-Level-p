import ClassicalFPP.SelectedTemperedProjection

/-! An idempotent of the inducing representation fixing the chosen
quotient throughout a real family. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀


open OrdinaryInduction ClassicalFPP.SectionFour
set_option maxHeartbeats 500000
set_option maxRecDepth 2200
set_option allowUnsafeReducibility true in
attribute [local irreducible] NormalizedData.parameterFunctor

variable {C l : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates C l} [L.Presentation] {Λ I : Type} [Fintype I]

/-- The chosen projection is induced by one and the same
endomorphism of the inner induction. In particular it can be
formed before applying a moving split character. -/
theorem selected_inducing_summand
    (D : CompactWeightData P)
    (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (N : NormalizedData P.pairCoordinates L)
    (hP : EnvelopingCoaction.PreservesBracket P.pairCoordinates.adjoint)
    (χ : Λ → PairCharacter N.parabolicData.parabolicPair) (o : Λ)
    {U : I → Representations.{0} L} (b : Bicone U) (hb : b.IsBilimit)
    {V : Representations.{0} L} (f : V ≅ b.pt)
    {X Y W : Λ → Representations.{0} P.pairCoordinates}
    (q : ∀ v, X v ⟶ Y v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (hY : ∀ v, (Y v).IsIrreducible)
    (δ : CompactType A₀) (hδ : ∀ v, δ.Occurs (Y v).coaction)
    (hm : ∀ v, letI := δ.action; letI := (X v).coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) (X v).V) = 1)
    (a : ∀ v, X v ⟶ W v) :
    let G := fun v ↦ N.parameterFunctor (χ v) hP
    (∀ v i, δ.Occurs ((G v).obj (U i)).coaction ↔ δ.Occurs ((G o).obj (U i)).coaction) →
    ∀ e : ∀ v, X v ≅ (G v).obj V,
    (∀ v i, PositiveLanglandsImage D ((G v).map (b.ι i ≫ f.inv) ≫ (e v).inv ≫ a v)) →
    ∃ i : I, let p := f.hom ≫ b.π i ≫ b.ι i ≫ f.inv
      (∀ v, δ.Occurs ((G v).obj (U i)).coaction) ∧
      ∀ v, let r := (e v).hom ≫ (G v).map p ≫ (e v).inv
        r ≫ q v = q v ∧ r ≫ a v ≠ 0 ∧
        (Representations.linearMap (r ≫ a v)).ker = (Representations.linearMap (q v)).ker := by
  intro G hc e ha
  have hs (v : Λ) := selected_projection_kernel D ((G v).mapBicone b)
    (N.parameterFunctor_tempered_bilimit (χ v) hP b hb) ((e v) ≪≫ (G v).mapIso f)
    (q v) (hq v) (hY v) hred δ (hδ v) (hm v) (a v) (fun i ↦ by
      change PositiveLanglandsImage D ((G v).map (b.ι i) ≫
        ((G v).map f.inv ≫ (e v).inv) ≫ a v)
      simpa only [Functor.map_comp, Category.assoc] using ha v i)
  obtain ⟨i, hi, hui, _⟩ := hs o
  refine ⟨i, fun v ↦ (hc v i).mpr hi, ?_⟩
  intro v
  obtain ⟨j, hj, _, he⟩ := hs v
  have hji := hui j ((hc v j).mp hj)
  subst j
  let r := ((e v).hom ≫ (G v).map f.hom) ≫ (G v).map (b.π i) ≫
    (G v).map (b.ι i) ≫ (G v).map f.inv ≫ (e v).inv
  change r ≫ q v = q v ∧ r ≫ a v ≠ 0 ∧
    (Representations.linearMap (r ≫ a v)).ker = (Representations.linearMap (q v)).ker at he
  simpa only [r, Functor.map_comp, Category.assoc] using he

end ClassicalFPP.SectionThree
