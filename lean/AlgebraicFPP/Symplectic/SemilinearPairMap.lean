import AlgebraicFPP.Symplectic.SemilinearExact

/-! Conjugate-linear identifications respecting both actions of algebraic pairs. -/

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

/-- A conjugate-linear equivalence carrying the Lie action along `s`
and the matrix coefficients along `a`. -/
structure AntiIso (a : A ≃ₛₗ[starRingEnd ℂ] A') (s : g ≃ₛₗ[starRingEnd ℂ] g')
    (X : Representations.{u} P) (X' : Representations.{u} P') where
  e : X.V ≃ₛₗ[starRingEnd ℂ] X'.V
  lie : ∀ z x, e (X.action z x) = X'.action (s z) (e x)
  compact : ∀ x, X'.coact (e x) = TensorProduct.congr e a (X.coact x)

namespace AntiIso
open Antilinear
variable {a : A ≃ₛₗ[starRingEnd ℂ] A'} {s : g ≃ₛₗ[starRingEnd ℂ] g'}
  {X Y : Representations.{u} P} {X' Y' : Representations.{u} P'}

/-- The inverse identification. -/
def symm (L : AntiIso a s X X') : AntiIso a.symm s.symm X' X where
  e := L.e.symm
  lie z x := by
    apply L.e.injective
    rw [L.e.apply_symm_apply,L.lie,s.apply_symm_apply,L.e.apply_symm_apply]
  compact x := by
    obtain ⟨x,rfl⟩ := L.e.surjective x
    rw [L.e.symm_apply_apply,L.compact]
    exact ((TensorProduct.congr L.e a).symm_apply_apply _).symm

variable {B B' h h' : Type*}
    [CommRing B] [Bialgebra ℂ B] [CommRing B'] [Bialgebra ℂ B']
    [LieRing h] [LieAlgebra ℂ h] [LieRing h'] [LieAlgebra ℂ h']
    {Q : GKCoordinates B h} [Q.Presentation] {Q' : GKCoordinates B' h'} [Q'.Presentation]
variable {b : B ≃ₛₗ[starRingEnd ℂ] B'} {t : h ≃ₛₗ[starRingEnd ℂ] h'}
  {Z : Representations.{u} Q} {Z' : Representations.{u} Q'}

/-- The two restriction maps form commutative squares with the
conjugate-linear maps on the Lie and coordinate algebras. -/
theorem restrict (L : AntiIso a s X X') (R : AntiIso b t Z Z')
    {j : h →ₗ⁅ℂ⁆ g} {j' : h' →ₗ⁅ℂ⁆ g'} {r : A →ₗ[ℂ] B} {r' : A' →ₗ[ℂ] B'}
    (hj : ∀ z, s (j z) = j' (t z)) (hr : ∀ c, b (r c) = r' (a c))
    {f : X.V →ₗ[ℂ] Z.V} (hf : IntertwinesRestriction j r X Z f) :
    IntertwinesRestriction j' r' X' Z' (hom L.e R.e f) := by
  constructor
  · intro z x
    obtain ⟨z,rfl⟩ := t.surjective z
    obtain ⟨x,rfl⟩ := L.e.surjective x
    rw [← hj,← L.lie,eval,hf.1,R.lie,eval]
  have tensor (v : X.V ⊗[ℂ] A) :
      TensorProduct.congr R.e b (TensorProduct.map f r v) =
        TensorProduct.map (hom L.e R.e f) r' (TensorProduct.congr L.e a v) := by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x c => rw [TensorProduct.map_tmul,TensorProduct.congr_tmul,
        TensorProduct.congr_tmul,TensorProduct.map_tmul,eval,hr]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := L.e.surjective x
  have he : Z.coact (f x) = TensorProduct.map f r (X.coact x) :=
    LinearMap.congr_fun hf.2 x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,eval,R.compact,he,L.compact,tensor]

theorem restrict_iff (L : AntiIso a s X X') (R : AntiIso b t Z Z')
    {j : h →ₗ⁅ℂ⁆ g} {j' : h' →ₗ⁅ℂ⁆ g'} {r : A →ₗ[ℂ] B} {r' : A' →ₗ[ℂ] B'}
    (hj : ∀ z, s (j z) = j' (t z)) (hr : ∀ c, b (r c) = r' (a c))
    (f : X.V →ₗ[ℂ] Z.V) :
    IntertwinesRestriction j' r' X' Z' (hom L.e R.e f) ↔
      IntertwinesRestriction j r X Z f := by
  refine ⟨fun h ↦ ?_,L.restrict R hj hr⟩
  have hj' (z) : s.symm (j' z) = j (t.symm z) := by
    rw [← s.injective.eq_iff,s.apply_symm_apply,hj,t.apply_symm_apply]
  have hr' (c) : b.symm (r' c) = r (a.symm c) := by
    rw [← b.injective.eq_iff,b.apply_symm_apply,hr,a.apply_symm_apply]
  have h' := L.symm.restrict R.symm hj' hr' h
  change IntertwinesRestriction j r X Z ((hom L.e R.e).symm (hom L.e R.e f)) at h'
  rwa [LinearEquiv.symm_apply_apply] at h'

theorem intertwines_iff (L : AntiIso a s X X') (R : AntiIso a s Y Y')
    (f : X.V →ₗ[ℂ] Y.V) :
    X'.Intertwines Y' (hom L.e R.e f) ↔ X.Intertwines Y f :=
  L.restrict_iff R (fun _ ↦ rfl) (fun _ ↦ rfl) f

end AntiIso

/-- Every object of either category has a conjugate in the other category. -/
structure AntiTransport (P : GKCoordinates A g) [P.Presentation]
    (P' : GKCoordinates A' g') [P'.Presentation] (a : A ≃ₛₗ[starRingEnd ℂ] A')
    (s : g ≃ₛₗ[starRingEnd ℂ] g') where
  obj : Representations.{u} P → Representations.{u} P'
  iso : ∀ X, AntiIso a s X (obj X)
  onto : ∀ X' : Representations.{u} P', ∃ X : Representations.{u} P, Nonempty (AntiIso a s X X')

end ClassicalFPP.Representations
