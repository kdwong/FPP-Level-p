import AlgebraicFPP.Symplectic.NonzeroProjector

/-! A nonzero component of a finite-dimensional vector space
in a normalized induction in stages. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
  {S : Representations.{0} P} {Z : Representations.{0} Q}

/-- For an induction with natural evaluation, a nonzero evaluation
on a finite-dimensional space selects a simple direct summand of
the inducing module. The projection of the original space onto its
induction is nonzero. -/
theorem LocallyFiniteSum.select_induced (hZ : Z.LocallyFiniteSum)
    (F : Representations.{0} Q ⥤ Representations.{0} P) (e : S ≅ F.obj Z)
    (ev : ∀ U, (F.obj U).V →ₗ[ℂ] U.V)
    (hn : ∀ {U} (p : Z ⟶ U), (ev U).comp (linearMap (F.map p)) =
      (linearMap p).comp (ev Z))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] S.V)
    (hf : (ev Z).comp ((linearMap e.hom).comp f) ≠ 0) :
    ∃ (U : Representations.{0} Q) (j : U ⟶ Z) (p : Z ⟶ U),
      U.IsIrreducible ∧ j ≫ p = 𝟙 U ∧ (linearMap (e.hom ≫ F.map p)).comp f ≠ 0 := by
  obtain ⟨m,W,b,a,hi,i,h⟩ := hZ.nonzero_projector _ hf
  let j := b.ι i ≫ a.inv
  let p := a.hom ≫ b.π i
  have hj : j ≫ p = 𝟙 (W i) := by
    simp [j,p,Category.assoc]
  refine ⟨W i,j,p,hi i,hj,fun hz ↦ h ?_⟩
  apply LinearMap.ext
  intro v
  change linearMap j (linearMap p (ev Z (linearMap e.hom (f v)))) = 0
  have he := LinearMap.congr_fun (hn p) (linearMap e.hom (f v))
  have h₀ : linearMap (F.map p) (linearMap e.hom (f v)) = 0 :=
    LinearMap.congr_fun hz v
  change ev (W i) (linearMap (F.map p) (linearMap e.hom (f v))) =
    linearMap p (ev Z (linearMap e.hom (f v))) at he
  rw [← he,h₀,map_zero,map_zero]

end ClassicalFPP.Representations
