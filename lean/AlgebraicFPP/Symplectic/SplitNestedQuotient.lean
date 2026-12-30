import AlgebraicFPP.Symplectic.SplitResidualFactor
import AlgebraicFPP.Symplectic.SplitLineQuotient
import AlgebraicFPP.Symplectic.SimpleTensorQuotient

/-! Agreement of the ordinary line data for a direct and a successive restriction. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


/-- Equal retained rows and equal ordered inclusions of the two copies
of the same axes suffice to retain the ordinary inducing character.
The map between the original inducing modules is only required to be
equivariant for the smaller Levi algebra. -/
theorem residual_lines {n r m s : ℕ}
    {B C g h : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    (ρ : g → SpLie n) (σ : h → SpLie r) (hi : Function.Injective ρ)
    (a : Fin r → Fin n) (b : Fin m → Fin n) (b' : Fin s → Fin r)
    (e : m = s) (ha : ∀ i : Fin m, a (b' (Fin.cast e i)) = b i)
    (η : Fin m → ℤ) (η' : Fin s → ℤ) (hη : Antitone η) (hη' : Antitone η')
    (hr : ∀ i : Fin m, η' (Fin.cast e i) = η i)
    (Z : Representations.{0} P) (J : Representations.{0} Q) (hn : Nontrivial J.V)
    (j : h → g) (hj : ∀ x, ExtendsOn a (ρ (j x)) (σ x))
    (F : Z.V →ₗ[ℂ] J.V) (hF : Function.Surjective F)
    (hL : ∀ x z, F (Z.action (j x) z) = J.action x (F z))
    {M : HC.{0} (splitSymplecticPresentation m).pair}
    {Y : HC.{0} (splitSymplecticPresentation s).pair}
    (hM : IsResidual ρ b Z M) (hY : IsResidual σ b' J Y)
    {L : OrdinaryLines} (hl : NormalLines M η hη L) : NormalLines Y η' hη' L := by
  subst s
  have he : a ∘ b' = b := funext ha
  have he' : η' = η := funext hr
  subst η'
  obtain ⟨_,u,W,T,hu,hT,ht⟩ := hM
  obtain ⟨hy,v,W',S,hv,hS,hs⟩ := hY
  have hcomp (x : SpLie m) : j (v x) = u x := by
    apply hi
    have hh := (hj (v x)).trans (hv x)
    rw [he] at hh
    exact hh.unique (hu x)
  letI := Module.Finite.of_injective (originalSymplecticCartanPair m).inclusion.toLinearMap
    (originalSymplecticCartanPair m).injective_inclusion
  refine normalLines_quotient (X := M) (Y := Y) hy ?_ hl
  exact Representations.simple_quotient_of_tensor_factors
    (ABPTV.inCoordinates (splitSymplecticPresentation m) M)
    (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    (compactCoordinateAlgebraicPointsSeparate m) (compactOriginalCoordinate_connected m)
    hy Z J hn j u v hcomp T hT.2 ht S hS hs F hF hL

end Retained

end ClassicalFPP.SectionFour
