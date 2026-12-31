import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFullLinearBlocks
import AlgebraicFPP.PlaneRelativeSimplicity

/-! Irreducibility at every positive collision from the full linear classification. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open Representations in
private theorem inj_ret {A' V : Type} [CommRing A'] [HopfAlgebra ℂ A'] [LieRing V]
    [LieAlgebra ℂ V] {P' : GKCoordinates A' V} [P'.Presentation]
    {X Y : Representations.{0} P'} (f : X ⟶ Y) (p : Y ⟶ X) (hip : f ≫ p = 𝟙 X) :
    Function.Injective (Representations.linearMap f) := by
    apply Function.LeftInverse.injective (g := linearMap p)
    intro v
    change (linearMap p ∘ₗ linearMap f) v = v
    rw [←linearMap_comp,hip,linearMap_id]
    rfl

namespace SplitMatrices
variable {F : SplitMatrices P r J}

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  [pM : (splitLevi P (F.H a.val)).Presentation]
  {D : PlaneFlags P (splitLevi P (F.H a.val)) U r} {ν ξ : Dual ℂ U}

open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

namespace CommonInner
variable {k : ℂ} [pL : (splitLevi P (F.H (face x a))).Presentation]
    (T : CommonInner F (rationalStabilizerRestriction P.adjoint (F.H (face x a))) k
      D ν ξ (splitLevi P (F.H (face x a))) a x (moving l x h))
    (Z : Representations.{0} (splitLevi P (F.H a.val)))

variable (hf : FiniteDimensional ℂ
      ((T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶
       (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z))
    (hs : ∀ {V : Representations.{0} (splitLevi P (F.H (face x a)))}
      (f : V ⟶ (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (T.I.parameterFunctor (zeroTwist T.I) pL.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)


variable (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal)


variable (P₀ : Planes m l x h)



variable (E : CompactWeightData P)



open OrthogonalPlanes PairedLines PlaneRotation
variable {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    (W : OrthogonalPlanes F R Θ) (S : Signed R Θ 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ t, deriv c t = F.L (P.inclusion t))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)

include P₀ W hd hc in
theorem simple_of_linear {μ : CompactType A}
    (hG : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H a.val)) (F.H a.val) (D.flag a))
    (lift : ∀ {n : ℕ} (u : Fin n ↪ Fin r), (S.onList u).pair.Simultaneous c)
    (H : FullLinearBlocks S c a Z l x h) :
    T.RelativeSimple Z hf hs E μ := by
  intro t d ht ho ps Y X f p hu hip hw
  by_cases eq : PositiveCollision (SignedOrder.line x (moving l x h) t)
  · obtain ⟨n,u,he,hL⟩ := H t d ht ho eq
    obtain ⟨hb,hb',he'⟩ := support_ray u he P₀ t a
    have h₁ : SRV.elementCentralizer (F.H a.val) ≤ SRV.elementCentralizer (F.H (face x a)) :=
      (F.axes _).centralizer_le (F.axes _) F.faithful (fun _ _ hh ↦ congrArg _ (grade_injective a hh))
    obtain ⟨JH,hH,hT⟩ := hG.inner_graded T.flag T.R h₁
    cases hL with
    | of_tensor M' A₀ C₀ A₁ linear =>
      exact W.simple_relative S c hd hc u (line_nonneg P₀ t) hb hb' Z M' he' A₀ C₀ h₁
        Y.sublevi linear (fun j ↦ (P₀.degrees (u j)).1) (lift u)
        (hG.inner_compact T.flag T.R) T.R.inner JH hH hT
        (Y.flag.inner_compact Y.outer Y.R) A₁ (Y.relative_graded P₀ W S u hb)
        Y.R.inner Y.onto X f (inj_ret f p hip) hu
  exact Y.simple_of_distinct P₀ eq X hu

#print axioms simple_of_linear
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
