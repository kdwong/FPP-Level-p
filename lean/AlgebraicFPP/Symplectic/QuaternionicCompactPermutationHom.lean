import AlgebraicFPP.Symplectic.QuaternionicCompactSourcePermutation
import AlgebraicFPP.Symplectic.QuaternionicCompactTargetPermutation
import AlgebraicFPP.Symplectic.CompactPermutationHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners

/-! Rational Frobenius spaces on the quaternionic inducing group are independent of the ordering. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 810000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicLieCentralizerHopfIdeal quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

private theorem homEquiv_of_point_conjugacies
    {B V W W' G : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    (hB : AlgebraicPointsSeparate B) (c : TauCeti.Comodule ℂ B V)
    (d : TauCeti.Comodule ℂ B W) (d' : TauCeti.Comodule ℂ B W')
    (x : G → B →ₐ[ℂ] ℂ) (e : G ≃ G) (hx : Function.Surjective x)
    (hs : ∃ E : V ≃ₗ[ℂ] V, ∀ g v, E (atPoint (x g) c v) = atPoint (x (e g)) c (E v))
    (ht : ∃ F : W ≃ₗ[ℂ] W', ∀ g w, F (atPoint (x g) d w) = atPoint (x (e g)) d' (F w)) :
    letI := c
    letI := d
    letI := d'
    Nonempty (Hom ℂ B V W ≃ₗ[ℂ] Hom ℂ B V W') := by
  obtain ⟨E, hE⟩ := hs
  obtain ⟨F, hF⟩ := ht
  exact ⟨homEquiv_of_relabel hB c d d' x (x ∘ e) hx (hx.comp e.surjective) E F hE hF⟩

variable (s m : ℕ)
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
local notation "Sp[" n "]" => Matrix.symplecticGroup (Fin n) ℂ
local notation "M₀" => ((Fin s → Sp[1]) × Sp[m])
local notation "ι₀" => quaternionicOrdinaryCompactProductHom s m ℂ
local notation "p₀" => quaternionicOrdinaryCompactProductEval s m d

local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s

theorem compact_permutation_hom (π : Equiv.Perm (Fin s)) (lam : Fin s → ℕ)
    (δ : CompactType A₀) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    letI := (Z (lam ∘ π.symm)).coaction
    Nonempty (Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V ≃ₗ[ℂ]
      Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z (lam ∘ π.symm)).V) := by
  exact homEquiv_of_point_conjugacies
    (quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate s m)
    (corestrictRationalComodule (r).toCoalgHom δ.action)
    (Z lam).coaction (Z (lam ∘ π.symm)).coaction (p₀) (lineReordering s m π)
    (quaternionicResidualOrdinaryCompactProductEval_surjective s m)
    (compact_source_permutation s m π δ) (compact_target_permutation s m π lam)

end ClassicalFPP.SectionFive
