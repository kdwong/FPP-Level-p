import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalTempered
import AlgebraicFPP.PrincipalOppositeDatum
import AlgebraicFPP.PrincipalPositiveFactor
import AlgebraicFPP.PrincipalStageOpposition

/-! Positive induction on the open face and Cartan conjugacy of the quotient. -/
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
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [ρP : P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}

variable {I : Finset (Fin r)} {k : ℂ}
local notation "par" => SignedOrder.line x I
local notation "z₀" => interiorParameter x I


namespace Grouped
open Representations SectionSeven.Orientation
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {F} (T : Grouped F v k D ν ξ Q a x I)
    (Z : Representations.{0} M)

open Langlands.HarishChandra
variable (K : ABPTV.CompactRealization A) (C₀ : CartanEquivariant P)
    (E : CompactWeightData P) (d : ℕ) (h : MixedFrame.ZeroCommutant (T.innerModule Z))
local notation "L" => T.stage Z h
local notation "W₀" => D.member Z ν ξ
local notation "op" => SignedOrder.opposite a
variable (B₀ : ∀ t, D.member Z ν ξ t a ⟶ D.member Z ν ξ t (SignedOrder.opposite a))

def OnFace : Prop :=
  ∀ t, FixedRoots d (z₀) (par t) →
    Nonempty (IntegralComparison.PositiveFactor (Q := Q) (Z := T.innerModule Z) ((L).inductionAt t) C₀ E
      ((L).stages t) (B₀ t) (fun U ↦ OppositeDatum F K U v (par t)))

variable {T Z h K C₀ E d B₀}

theorem OnFace.positive (H : T.OnFace Z K C₀ E d h B₀)
    (hm : LineMotion d x I)
    (U : Representations.{0} Q) (i : U ⟶ T.innerModule Z) (p : T.innerModule Z ⟶ U)
    (hs : U.IsIrreducible) (hi : i ≫ p = 𝟙 U) (t : Ray) :
    SectionThree.PositiveLanglandsImage E ((L).inclusion i t ≫ B₀ t) :=
  ((Classical.choice (H t (fixed_roots hm t))).apply C₀ i p hs hi).1

theorem OnFace.opposition [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (H : T.OnFace Z K C₀ E d h B₀)
    (hm : LineMotion d x I) (hd : d = 0) (hc : r % 2 = 1)
    {ε δ : ℕ} {X : HC.{0} ρP.pair} {μ : CompactType A}
    (hf : FiniteTypeMultiplicities Z.coaction)
    (hl : E.IsLowest ((W₀) origin a).coaction μ) :
    OddOpposition (P := P) K x I ε δ X μ (fun t ↦ (W₀) t a) := by
  subst d
  refine stage_opposition K C₀ (D.compactPictures Z ν ξ hf) E (L) B₀
    (fun t ↦ D.determines Z ν ξ hf a t) hl (H.positive hm) ?_
  intro U i p hU hi Y h₀ t
  let V₁ : Representations.{0} Q := U
  have he : SignedOrder.line x I origin = x := by
    funext l
    simp [SignedOrder.line,move,origin]
    exact fun _ ↦ rfl
  have hD := ((Classical.choice (H origin (fixed_roots hm origin))).apply C₀ i p hU hi).2.mp h₀
  have ho : OppositeDatum F K V₁ v x :=
    Eq.mp (congrArg (OppositeDatum F K V₁ v) he) hD
  exact ((Classical.choice (H t (fixed_roots hm t))).apply C₀ i p hU hi).2.mpr (OppositeDatum.along (Q := Q) (V₀ := V₁) ho hm hc t)

#print axioms OnFace.positive
#print axioms OnFace.opposition
end Grouped
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
