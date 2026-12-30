import AlgebraicFPP.Symplectic.SemilinearAdjunction

/-! Conjugate-linear transport of complexes, resolutions and cohomology. -/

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

open Antilinear

namespace AntiTransport
variable (T : AntiTransport.{u} P P' a s)

/-- The image of a cochain complex. -/
def cochain (J : Cochain.{u} P) : Cochain.{u} P' where
  term i := T.obj (J.term i)
  d i := hom (T.iso (J.term i)).e (T.iso (J.term (i+1))).e (J.d i)
  intertwines i := ((T.iso _).intertwines_iff (T.iso _) _).mpr (J.intertwines i)
  square_zero i := by rw [comp,J.square_zero,map_zero]

/-- The image of an injective resolution, with the prescribed
identification of the object to be resolved. -/
def resolution (L : AntiIso a s X X') (I : InjectiveResolution.{u} X) :
    InjectiveResolution.{u} X' where
  toCochain := T.cochain I.toCochain
  augmentation := hom L.e (T.iso (I.term 0)).e I.augmentation
  augmentation_intertwines :=
    (L.intertwines_iff (T.iso _) _).mpr I.augmentation_intertwines
  augmentation_injective := (injective_iff _ _ _).mpr I.augmentation_injective
  exact_zero := exact_at L.e (T.iso (I.term 0)).e (T.iso (I.term 1)).e I.exact_zero
  exact_succ i := exact_at (T.iso (I.term i)).e (T.iso (I.term (i+1))).e
    (T.iso (I.term (i+2))).e (I.exact_succ i)
  injective i := T.injective (T.iso (I.term i)) (I.injective i)

theorem boundary_iff (J : Cochain.{u} P) (n : ℕ) (v : (J.term n).V) :
    (T.iso (J.term n)).e v ∈ (T.cochain J).boundaries n ↔ v ∈ J.boundaries n := by
  cases n with
  | zero =>
    rw [Cochain.boundaries,Cochain.boundaries,Submodule.mem_bot,Submodule.mem_bot]
    exact map_eq_zero_iff _ (T.iso (J.term 0)).e.injective
  | succ n =>
    exact mem_range (T.iso (J.term n)).e (T.iso (J.term (n+1))).e (J.d n) v

/-- The picture of cycles modulo boundaries commutes with conjugation. -/
theorem cohomology (L : AntiIso a s X X') {J : Cochain.{u} P} {n : ℕ}
    (h : J.IsCohomology n X) : (T.cochain J).IsCohomology n X' := by
  obtain ⟨Z,i,p,hi,hp,mi,ri,ep,kp⟩ := h
  let E := T.iso Z
  let D := T.iso (J.term n)
  refine ⟨T.obj Z,hom E.e D.e i,hom E.e L.e p,
    (E.intertwines_iff D i).mpr hi,(E.intertwines_iff L p).mpr hp,
    (injective_iff _ _ _).mpr mi,exact_at E.e D.e (T.iso (J.term (n+1))).e ri,
    Antilinear.surjective _ _ ep,?_⟩
  ext z
  obtain ⟨z,rfl⟩ := E.e.surjective z
  rw [mem_ker,kp,Submodule.mem_comap,Submodule.mem_comap]
  have ht := Antilinear.eval E.e D.e i z
  exact (T.boundary_iff J n (i z)).symm.trans
    (Iff.of_eq (congrArg (fun v : (T.obj (J.term n)).V ↦ v ∈ (T.cochain J).boundaries n) ht.symm))

variable {B B' : Type*} [CommRing B] [Bialgebra ℂ B] [CommRing B'] [Bialgebra ℂ B']
    {Q : GKCoordinates B g} [Q.Presentation] {Q' : GKCoordinates B' g'} [Q'.Presentation]
    {b : B ≃ₛₗ[starRingEnd ℂ] B'}
    {W : Representations.{u} Q} {W' : Representations.{u} Q'}
    (S : AntiTransport.{u} Q Q' b s)

include T S in
/-- Conjugation carries the derived Zuckerman functor to the functor
for the conjugate restriction of functions, in every degree. -/
theorem derived (L : AntiIso a s X X') (R : AntiIso b s W W')
    {r : A →ₗ[ℂ] B} {r' : A' →ₗ[ℂ] B'} (hr : ∀ c, b (r c) = r' (a c))
    {n : ℕ} (h : IsDerivedZuckerman r n W X) : IsDerivedZuckerman r' n W' X' := by
  obtain ⟨I,J,e,hz,hd,hc⟩ := h
  refine ⟨S.resolution R I,T.cochain J,
    fun i ↦ hom (T.iso (J.term i)).e (S.iso (I.term i)).e (e i),
    fun i ↦ T.zuckerman (T.iso (J.term i)) (S.iso (I.term i)) hr (hz i),
    ?_,T.cohomology L hc⟩
  intro i
  dsimp only [cochain,resolution]
  rw [comp,comp,hd]

end AntiTransport
end ClassicalFPP.Representations
