import AlgebraicFPP.Symplectic.LocalBicone
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation
import ClassicalFPP.OrdinaryInductionEvaluation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Finite sums of induced summands containing a prescribed vector. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour ClassicalFPP.Representations
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation]
    {L : GKCoordinates B l} [L.Presentation] {X : Representations.{0} P}
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (T : Representations.{0} L) (χ : PairCharacter N.parabolicData.parabolicPair)

local notation "G" => (N.parameterFunctor χ hP)

/-- Evaluate the compact translates of a single vector. Their values
lie in a finite-dimensional subspace of the inducing representation.
Consequently the sum of finitely many irreducible summand projections
on the inducing representation induces an operator fixing the vector. -/
theorem finite_induced_support (hT : T.LocallyFiniteSum)
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (e : X ≅ (G).obj T) (x : X.V) :
    ∃ (m : ℕ) (U : Fin m → Representations.{0} L) (b : Bicone U) (f : T ≅ b.pt),
      (∀ i, (U i).IsIrreducible) ∧
      ∑ i, linearMap (((e ≪≫ (G).mapIso f).hom ≫ ((G).mapBicone b).π i) ≫
        ((G).mapBicone b).ι i ≫ (e ≪≫ (G).mapIso f).inv) x = x := by
  classical
  let Z := (G).obj T
  let _ := Z.coaction
  let y := linearMap e.hom x
  obtain ⟨S, hS, hy⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) y
  let _ : FiniteDimensional ℂ S := hS
  let ev := N.parameterEvaluation hP χ T
  obtain ⟨m, U, b, f, hi, hfix⟩ := hT.fixes_map (ev.comp S.subtype.toLinearMap)
  let p := ∑ i, f.hom ≫ b.π i ≫ b.ι i ≫ f.inv
  have hp : linearMap ((G).map p) y = y := by
    apply sub_eq_zero.mp
    apply N.parameterEvaluation_orbit_separating hP T χ hA hspan
    intro a
    rw [map_sub, map_sub, sub_eq_zero]
    have ha := atPoint_natural a.ofConv (linearMap ((G).map p))
      (morphism_intertwines ((G).map p)).2.symm y
    have hs := atPoint_natural a.ofConv S.subtype.toLinearMap S.subtype.map_coact (⟨y, hy⟩ : S)
    let u : S := atPoint a.ofConv S.instComodule (⟨y, hy⟩ : S)
    change atPoint a.ofConv Z.coaction y = S.subtype u at hs
    calc
      _ = ev (linearMap ((G).map p) (atPoint a.ofConv Z.coaction y)) := congrArg ev ha
      _ = linearMap p (ev (atPoint a.ofConv Z.coaction y)) :=
        LinearMap.congr_fun (N.parameterEvaluation_map hP χ T p) _
      _ = ev (atPoint a.ofConv Z.coaction y) := by
        rw [hs]
        exact LinearMap.congr_fun hfix u
  refine ⟨m, U, b, f, hi, ?_⟩
  let v : (X ⟶ X) →+ X.V :=
    { toFun := fun q ↦ linearMap q x
      map_zero' := by rw [linearMap_zero, LinearMap.zero_apply]
      map_add' := fun q r ↦ by rw [linearMap_add, LinearMap.add_apply] }
  have hx : v (e.hom ≫ (G).map p ≫ e.inv) = x := by
    change linearMap e.inv (linearMap ((G).map p) y) = x
    rw [hp]
    exact LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) x
  have he : ∑ i, ((e ≪≫ (G).mapIso f).hom ≫ ((G).mapBicone b).π i) ≫
      ((G).mapBicone b).ι i ≫ (e ≪≫ (G).mapIso f).inv = e.hom ≫ (G).map p ≫ e.inv := by
    change ∑ i, ((e.hom ≫ (G).map f.hom) ≫ (G).map (b.π i)) ≫
      (G).map (b.ι i) ≫ (G).map f.inv ≫ e.inv = _
    unfold p
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Functor.map_comp, Category.assoc]
  rw [← he, map_sum] at hx
  exact hx

end ClassicalFPP.OrdinaryInduction.NormalizedData
