import AlgebraicFPP.SelectedCompactSummand
import AlgebraicFPP.OrientationRetraction

/-! Lemma 7.5 on the summand selected by a compact type.
Only complete reducibility is required of the ambient induction. -/
noncomputable section
open CategoryTheory Representation Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open RationalComodule Representations
variable {A g K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  [Group K] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (X : Representations.{0} P) {χ : K →* ℤˣ} {r : K}
  {μ : Representation ℂ K V}

include hk in
/-- A determinant-stable compact type of multiplicity one selects an
oriented simple summand. The two parts of this same summand are simple
and inequivalent on the subgroup of positive determinant. -/
theorem lemma75_selected (h : X.LocallyFiniteSum)
    (R : Reflection χ r) (L : Orientation χ μ)
    (hm : finrank ℂ (μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ)) = 1)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (comm : ∀ Y v, T.op (X.action Y v) = X.action Y (T.op v)) :
    ∃ (Y : Representations.{0} P) (i : Y ⟶ X) (q : X ⟶ Y)
        (S : Orientation χ ((pointRepresentation Y.coaction).comp κ)),
      Y.IsIrreducible ∧ i ≫ q = 𝟙 Y ∧
      (∀ f : μ.IntertwiningMap ((pointRepresentation X.coaction).comp κ),
        ∀ u, linearMap i (linearMap q (f u)) = f u) ∧
      (∀ y, linearMap i (S.op y) = T.op (linearMap i y)) ∧
      (∀ v, linearMap q (T.op v) = S.op (linearMap q v)) ∧ S.Splits Y.action := by
  obtain ⟨Y,i,q,hy,hi,hfix⟩ := h.selected_compact_summand κ μ hm
  let ρ := (pointRepresentation X.coaction).comp κ
  let σ := (pointRepresentation Y.coaction).comp κ
  have hd : 0 < finrank ℂ (μ.IntertwiningMap ρ) := hm.symm ▸ Nat.one_pos
  let _ : Nontrivial (μ.IntertwiningMap ρ) := Module.nontrivial_of_finrank_pos hd
  let _ : FiniteDimensional ℂ (μ.IntertwiningMap ρ) := Module.finite_of_finrank_pos hd
  obtain ⟨f,hf⟩ := exists_ne (0 : μ.IntertwiningMap ρ)
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! hn
    exact hf (IntertwiningMap.ext (LinearMap.ext hn))
  have hqi (w) : linearMap q (linearMap i w) = w :=
    LinearMap.congr_fun (congrArg linearMap hi) w
  have hir := joint_irreducible κ hk Y hy
  obtain ⟨S,hS,hc⟩ := T.on_summand L comm (restrictMorphism κ i) (restrictMorphism κ q)
    (morphism_intertwines i).1 (morphism_intertwines q).1 hqi hir hfix f u hu
  obtain ⟨p,hp,hor⟩ := orientation_retraction κ hk i q hi T S comm hc hS
  refine ⟨Y,i,p,S,hy,hp,?_,hS,hor,?_⟩
  · intro l v
    have hpi (w) : linearMap p (linearMap i w) = w :=
      LinearMap.congr_fun (congrArg linearMap hp) w
    rw [← hfix l v,hpi]
  have hinj : Function.Injective (linearMap i) := Function.LeftInverse.injective hqi
  let _ : Nontrivial (μ.IntertwiningMap σ) := by
    refine ⟨(restrictMorphism κ q).comp f,0,fun e ↦ hu ?_⟩
    have he : linearMap q (f u) = 0 := congrArg (fun m : μ.IntertwiningMap σ ↦ m u) e
    rw [← hfix f u,he,map_zero]
  let _ : FiniteDimensional ℂ (μ.IntertwiningMap σ) :=
    Module.Finite.of_injective (IntertwiningMap.llcomp μ σ ρ (restrictMorphism κ i)) (by
      intro a b hab
      exact IntertwiningMap.ext (LinearMap.ext fun v ↦
        hinj (congrArg (fun m : μ.IntertwiningMap ρ ↦ m v) hab)))
  refine S.algebraic R hir (hir.scalar μ) ?_ hc
  intro Z
  refine ⟨atPoint (κ r).ofConv P.adjoint Z, fun v ↦ ?_⟩
  have e : σ r (Y.action Z (σ r v)) =
      Y.action (atPoint (κ r).ofConv P.adjoint Z) (σ r (σ r v)) :=
    Y.atPoint_action (κ r).ofConv Z (σ r v)
  rw [R.twice] at e
  have he := congrArg (σ r) e
  rw [R.twice] at he
  exact he

#print axioms lemma75_selected
end ClassicalFPP.SectionSeven
