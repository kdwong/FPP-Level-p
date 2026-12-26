import SharedGK.Evaluation

/-! Recovery of the original joint action after evaluation. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
namespace ClassicalFPP.GKModule

universe u
private theorem same_representation {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {ρ τ : Representation ℂ (FreeMonoid (K ⊕ g)) V}
    (hρ : algebraic P (Rep.of ρ)) (hτ : algebraic P (Rep.of τ))
    (f : (⟨Rep.of ρ, hρ⟩ : GK.{u} P) ⟶ (⟨Rep.of τ, hτ⟩ : GK.{u} P))
    (he : ρ = τ) (hf : GK.linear f = LinearMap.id) :
    ∃ e : (⟨Rep.of ρ, hρ⟩ : GK.{u} P) = ⟨Rep.of τ, hτ⟩, f = eqToHom e := by
  subst τ
  exact ⟨rfl, GK.hom_ext hf⟩

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} (R : P.toGKCoordinates.Presentation)

/-- The canonical comparison identifies the recovered object with the original
one by the identity on the underlying vector space. -/
theorem fromCoordinates_eqToHom (X : GK.{u} R.pair) :
    ∃ e : realize R (coordinates (P := P) R X) = X,
      (fromCoordinates (P := P) R X).hom = eqToHom e := by
  let Z := coordinates (P := P) R X
  refine same_representation (P := R.pair) (ρ := Langlands.HarishChandra.joint
      (R.action Z.coaction) Z.action) (τ := X.obj.ρ)
    (realize R Z).property X.property (fromCoordinates (P := P) R X).hom ?_ rfl
  unfold Z
  rw [coordinates_action]
  exact X.joint_eq.symm

end ClassicalFPP.GKModule
