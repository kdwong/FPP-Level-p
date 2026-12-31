import AlgebraicFPP.Symplectic.LocalBicone
import ClassicalFPP.AlgebraicKnappStein

/-! Selection in a semisimple inducing module, including equal real exponents. -/
noncomputable section
open CategoryTheory Representation Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.Representations
open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations.{0} P}

theorem LocallyFiniteSum.simple_retract (h : X.LocallyFiniteSum) (v : X.V) (hv : v ≠ 0) :
    ∃ (Y : Representations.{0} P) (i : Y ⟶ X) (q : X ⟶ Y),
      Y.IsIrreducible ∧ i ≫ q = 𝟙 Y ∧ linearMap q v ≠ 0 := by
  let φ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  have he : φ 1 = v := one_smul ℂ v
  obtain ⟨m,U,b,e,hs,hb⟩ := h.fixes_map φ
  let E : (X ⟶ X) →+ X.V :=
    { toFun := fun u ↦ linearMap u v
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have he' := LinearMap.congr_fun hb 1
  rw [LinearMap.comp_apply,he] at he'
  change E (∑ k, e.hom ≫ b.π k ≫ b.ι k ≫ e.inv) = v at he'
  rw [map_sum] at he'
  by_contra hn
  apply hv
  refine he'.symm.trans (Finset.sum_eq_zero ?_)
  intro k _
  have hret : (b.ι k ≫ e.inv) ≫ e.hom ≫ b.π k = 𝟙 (U k) := by simp
  have hz : linearMap (e.hom ≫ b.π k) v = 0 :=
    Classical.byContradiction fun hh ↦ hn ⟨U k,b.ι k ≫ e.inv,e.hom ≫ b.π k,hs k,hret,hh⟩
  change linearMap (b.ι k ≫ e.inv) (linearMap (e.hom ≫ b.π k) v) = 0
  rw [hz,map_zero]

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (μ : Representation ℂ K V)

/-- The entire isotypic component of multiplicity one is contained
in a single simple direct summand. -/
theorem LocallyFiniteSum.selected_compact_summand (h : X.LocallyFiniteSum)
    (hm : finrank ℂ (μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ)) = 1) :
    ∃ (Y : Representations.{0} P) (i : Y ⟶ X) (q : X ⟶ Y),
      Y.IsIrreducible ∧ i ≫ q = 𝟙 Y ∧
      ∀ f : μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ), ∀ w, linearMap i (linearMap q (f w)) = f w := by
  have : Nontrivial (μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hm]; decide)
  obtain ⟨f,hf⟩ := exists_ne (0 : μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ))
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hn
    exact hf (IntertwiningMap.ext (LinearMap.ext hn))
  obtain ⟨Y,i,q,hy,hi,hq⟩ := h.simple_retract _ hv
  refine ⟨Y,i,q,hy,hi,?_⟩
  let u := (restrictMorphism κ (q ≫ i)).comp f
  have hu : u ≠ 0 := by
    intro hzero
    have e : linearMap i (linearMap q (f v)) = 0 :=
      congrArg (fun l : μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ) ↦ l v) hzero
    have hqi (y) : linearMap q (linearMap i y) = y :=
      LinearMap.congr_fun (congrArg linearMap hi) y
    exact hq ((hqi _).symm.trans ((congrArg (linearMap q) e).trans (map_zero _)))
  intro l w
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hm l
  change linearMap i (linearMap q (a • linearMap i (linearMap q (f w)))) =
    a • linearMap i (linearMap q (f w))
  have hqi (y) : linearMap q (linearMap i y) = y :=
    LinearMap.congr_fun (congrArg linearMap hi) y
  rw [map_smul,map_smul,hqi]

end ClassicalFPP.Representations
