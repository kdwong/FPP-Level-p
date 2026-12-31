import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectInduction

/-! The two successive parabolic inductions on each ordered face of the ray. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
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

namespace SplitMatrices
variable {F : SplitMatrices P r J}

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "z₀" => face x a

open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

namespace CommonInner
variable {k : ℂ} {I : Finset (Fin r)}
    (T : CommonInner F v k D ν ξ Q a x I)
    (Z : Representations.{0} M)
local notation "J₀" => (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z

variable (hf : FiniteDimensional ℂ
      ((T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z ⟶
       (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z))
    (hs : ∀ {V : Representations.{0} Q}
      (f : V ⟶ (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z),
      Function.Injective (linearMap f) →
      ∃ p : (T.I.parameterFunctor (zeroTwist T.I) pQ.preservesBracket).obj Z ⟶ V, f ≫ p = 𝟙 V)


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal)

local notation "N₀" => T.stage Z hf hs
local notation "y" => SignedOrder.line x I
include K hr in
/-- One sorted realization works for every summand, with the same
outer parameter and the same evaluation comparison. -/
theorem collected
    (hv : Function.Surjective v)
    (t : Ray) (d : Grade r) (hd : Dominant (y t) d)
    (ho : Sorts x I t d a)
    (h₀ : (compactPair P v).adjoint.coact (F.H (face (y t) d)) =
      F.H (face (y t) d) ⊗ₜ[ℂ] (1:C))
    [pr : (splitLevi P (F.H (y t))).Presentation] :
    ∃ (L : (N₀).OtherOrder (D.member Z ν ξ t d))
      (O : NormalizedData P.pairCoordinates (splitLevi P (F.H (y t))))
      (J' : NormalizedData (splitLevi P (F.H (y t))) Q)
      (χ : PairCharacter O.parabolicData.parabolicPair),
      IsFlag P (rationalStabilizerRestriction P.adjoint (F.H (y t))) (F.H (y t)) O ∧
      χ.value.val = 1 ∧
      (∀ X, χ.differential X = k * κ (F.H (y t)) X.val) ∧
      J'.parabolicData.parabolic = L.data.parabolicData.parabolic.comap
        (SRV.elementCentralizer (F.H (y t))).incl ∧
      Function.Surjective J'.parabolicData.compact.coordinate ∧
      ∀ X : Representations.{0} Q, O.StagedEvaluation J' P.preservesBracket
        pr.preservesBracket χ (zeroTwist J') X L.data L.χ := by
  obtain ⟨L,hL,hl⟩ := T.sorted Z hf hs t d hd ho
  obtain ⟨O,J',R,χ,hO,hχ,hx,ha,hi,hv'⟩ := F.collect_parameter (y t) K hr hL hd hv h₀ k L.χ hl
  exact ⟨L,O,J',χ,hO,hχ,hx,hi,hv',fun X ↦
    R.induction P.preservesBracket pr.preservesBracket X L.χ χ L.trivial hχ ha⟩

#print axioms collected
end CommonInner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
