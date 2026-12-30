import AlgebraicFPP.Symplectic.SemilinearPairMap

/-! Conjugation of the two right adjunctions for algebraic pairs. -/

noncomputable section
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u

variable {A A' g g' : Type*}
    [CommRing A] [Bialgebra ℂ A] [CommRing A'] [Bialgebra ℂ A']
    [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
    {P : GKCoordinates A g} [P.Presentation] {P' : GKCoordinates A' g'} [P'.Presentation]
variable {a : A ≃ₛₗ[starRingEnd ℂ] A'} {s : g ≃ₛₗ[starRingEnd ℂ] g'}
  {X Y : Representations.{u} P} {X' Y' : Representations.{u} P'}
variable {B B' h h' : Type*}
    [CommRing B] [Bialgebra ℂ B] [CommRing B'] [Bialgebra ℂ B']
    [LieRing h] [LieAlgebra ℂ h] [LieRing h'] [LieAlgebra ℂ h']
    {Q : GKCoordinates B h} [Q.Presentation] {Q' : GKCoordinates B' h'} [Q'.Presentation]
variable {b : B ≃ₛₗ[starRingEnd ℂ] B'} {t : h ≃ₛₗ[starRingEnd ℂ] h'}
  {Z : Representations.{u} Q} {Z' : Representations.{u} Q'}

open Antilinear

namespace AntiTransport
variable (T : AntiTransport.{u} P P' a s)

include T

/-- The extension property for injective modules is preserved because
every submodule inclusion in the target lifts to the source. -/
theorem injective (L : AntiIso a s X X') (hi : X.IsInjective) :
    X'.IsInjective := by
  intro U' V' i' f' hi' hm' hf'
  obtain ⟨U,⟨M⟩⟩ := T.onto U'
  obtain ⟨V,⟨N⟩⟩ := T.onto V'
  obtain ⟨i,rfl⟩ := (hom M.e N.e).surjective i'
  obtain ⟨f,rfl⟩ := (hom M.e L.e).surjective f'
  obtain ⟨F,hF,e⟩ := hi U V i f ((M.intertwines_iff N i).mp hi')
    ((injective_iff _ _ _).mp hm') ((M.intertwines_iff L f).mp hf')
  refine ⟨hom N.e L.e F,(N.intertwines_iff L F).mpr hF,?_⟩
  rw [comp,e]

/-- The universal property of a counit is preserved when the Lie
inclusion and the restriction of functions commute with conjugation. -/
theorem counit (L : AntiIso a s X X') (R : AntiIso b t Z Z')
    {j : h →ₗ⁅ℂ⁆ g} {j' : h' →ₗ⁅ℂ⁆ g'} {r : A →ₗ[ℂ] B} {r' : A' →ₗ[ℂ] B'}
    (hj : ∀ z, s (j z) = j' (t z)) (hr : ∀ c, b (r c) = r' (a c))
    {e : X.V →ₗ[ℂ] Z.V}
    (h : ∀ (U : Representations.{u} P) (f : U.V →ₗ[ℂ] Z.V),
      IntertwinesRestriction j r U Z f →
        ∃! F : U.V →ₗ[ℂ] X.V, U.Intertwines X F ∧ e.comp F = f)
    (U' : Representations.{u} P') (f' : U'.V →ₗ[ℂ] Z'.V)
    (hf : IntertwinesRestriction j' r' U' Z' f') :
    ∃! F : U'.V →ₗ[ℂ] X'.V, U'.Intertwines X' F ∧ (hom L.e R.e e).comp F = f' := by
  obtain ⟨U,⟨M⟩⟩ := T.onto U'
  obtain ⟨f,rfl⟩ := (hom M.e R.e).surjective f'
  obtain ⟨F,⟨hF,hF'⟩,uniq⟩ := h U f ((M.restrict_iff R hj hr f).mp hf)
  refine ⟨hom M.e L.e F,⟨(M.intertwines_iff L F).mpr hF,?_⟩,?_⟩
  · rw [comp,hF']
  rintro G' ⟨hG,hG'⟩
  obtain ⟨G,rfl⟩ := (hom M.e L.e).surjective G'
  rw [comp] at hG'
  exact congrArg (hom M.e L.e)
    (uniq G ⟨(M.intertwines_iff L G).mp hG,(hom M.e R.e).injective hG'⟩)

theorem coinduced {Q : GKCoordinates A h} [Q.Presentation]
    {Q' : GKCoordinates A' h'} [Q'.Presentation]
    {W : Representations.{u} Q} {W' : Representations.{u} Q'}
    (L : AntiIso a s X X') (R : AntiIso a t W W')
    {j : h →ₗ⁅ℂ⁆ g} {j' : h' →ₗ⁅ℂ⁆ g'} (hj : ∀ z, s (j z) = j' (t z))
    (h : IsCoinduced j W X) : IsCoinduced j' W' X' := by
  obtain ⟨e,he,hu⟩ := h
  refine ⟨hom L.e R.e e,L.restrict R hj (r := LinearMap.id) (fun _ ↦ rfl) he,?_⟩
  exact T.counit L R hj (r' := LinearMap.id) (fun _ ↦ rfl) hu

theorem zuckerman {Q : GKCoordinates B g} [Q.Presentation]
    {Q' : GKCoordinates B' g'} [Q'.Presentation]
    {W : Representations.{u} Q} {W' : Representations.{u} Q'}
    (L : AntiIso a s X X') (R : AntiIso b s W W')
    {r : A →ₗ[ℂ] B} {r' : A' →ₗ[ℂ] B'} (hr : ∀ c, b (r c) = r' (a c))
    {e : X.V →ₗ[ℂ] W.V} (h : IsZuckerman r W X e) :
    IsZuckerman r' W' X' (hom L.e R.e e) :=
  ⟨L.restrict R (j := LieHom.id) (j' := LieHom.id) (fun _ ↦ rfl) hr h.1,
    T.counit L R (j := LieHom.id) (j' := LieHom.id) (fun _ ↦ rfl) hr h.2⟩

end AntiTransport
end ClassicalFPP.Representations
