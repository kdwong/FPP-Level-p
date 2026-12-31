import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallCharacters
import AlgebraicFPP.PlaneStationaryInduction

/-! Relative induction at a wall, with its grading, compact inclusion and evaluation. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a b : Grade r} {N : NormalizedData P.pairCoordinates M}
    (R : IsFlag P u (F.H a.val) N)

    {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
    {z d : Fin r → ℝ} {p q : Fin r ⊕ Fin r}
    {f : C →ₐc[ℂ] B} {I : NormalizedData Q M}
    (hI : InnerFlag.Compatible N f I.parabolicData)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "κ" => killingForm ℂ (G)
variable {O : NormalizedData P.pairCoordinates Q} (T : FlagRefinement N O I)

variable {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C} (S : IsFlag P v (F.H z) O)
  (Z : Representations.{0} M)
  (ht : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (ν : PairCharacter N.parabolicData.parabolicPair)
  (χ : PairCharacter O.parabolicData.parabolicPair)

structure RelativeSide (F : SplitMatrices P r J) (d : Fin r → ℝ) (u₀ : ℂ)
    (Z : Representations.{0} M)
    (ht : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (ν : PairCharacter N.parabolicData.parabolicPair)
    (χ : PairCharacter O.parabolicData.parabolicPair) where
  inner : NormalizedData Q M
  nest : FlagRefinement N O inner
  meets : inner.MeetsCompact
  H : inner.parabolicData.parabolic
  value : H.val.val = F.H d
  retract : (inner.parabolicData.projection H).val = F.H d
  flag : inner.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val
  positive : LinearMap.range inner.parabolicData.radicalEmbedding = positiveAdjointSpace H.val
  compatible : ∀ t, (inner.parabolicData.ambientPair.inclusion t).val = (M.inclusion t).val
  lift : ∀ X : V, ∃ Y : inner.parabolicData.parabolic, Y.val.val = X.val ∧
    inner.parabolicData.projection Y = X
  parameter : PairCharacter inner.parabolicData.parabolicPair
  trivial : parameter.value.val = 1
  height : parameter.differential H = 2*u₀
  parameter_sum : ∀ X, parameter.differential (nest.down X) + χ.differential (nest.inc X) = ν.differential X
  evaluation : O.StagedEvaluation inner P.preservesBracket ht χ parameter Z N ν

include R S in
theorem relative_side (hs : Wall.Point a b p q z) (hd : w d p < w d q)
    (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap)
    (e : f.comp v = u)
    (k u₀ : ℂ) (x y : Fin r → ℝ)
    (hfix : (compactPair P u).adjoint.coact (F.H y) = F.H y ⊗ₜ[ℂ] (1:B))
    (hν : ν.value.val = 1) (hχ : χ.value.val = 1)
    (hx : ∀ X, ν.differential X = k * κ (F.H x) X.val)
    (hy : ∀ X, χ.differential X = k * κ (F.H y) X.val)
    (hk : k * κ (F.H x) (F.H d) - k * κ (F.H y) (F.H d) = 2*u₀) :
    Nonempty (RelativeSide F d u₀ Z ht ν χ) := by
  obtain ⟨I,hI,⟨L⟩⟩ := F.induce_inside R S hs.left ha e
  obtain ⟨H,hH,hπ,hq,hr⟩ := F.relative_grading R hI S.centralizer hs hd
  obtain ⟨ξ,hξ,he,hcoh,hE⟩ := F.relative_evaluation R hI L Z ht k x y hfix ν χ hν hχ hx hy
  refine ⟨I,L,L.inner,H,hH,hπ,hq,hr,F.relative_inclusion R hI S,
    F.relative_lift R hI S.centralizer,ξ,hξ,?_,hcoh,hE⟩
  rw [he,hH,hk]

#print axioms relative_side
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
