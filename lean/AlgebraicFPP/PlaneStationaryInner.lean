import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFaceOrder
import AlgebraicFPP.PlaneDominantFlags
import AlgebraicFPP.PlaneInnerOrder
import AlgebraicFPP.PlaneFlagFace

/-! A single inner induction for the stationary and sorted flags of a ray. -/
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
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  (D : PlaneFlags P M U r) (ν ξ : Dual ℂ U)
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "z₀" => face x a

/-- The same inner zero-parameter induction works for all orders that
occur in the forward factorization. -/
structure CommonInner (F : SplitMatrices P r J) (v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C) (k : ℂ)
    (D : PlaneFlags P M U r) (ν ξ : Dual ℂ U)
    (Q : GKCoordinates C W) [Q.Presentation] (a : Grade r) (x : Fin r → ℝ)
    (indices : Finset (Fin r)) where
  I : NormalizedData Q M
  N : NormalizedData P.pairCoordinates Q
  R : FlagRefinement (D.flag a) N I
  flag : IsFlag P v (F.H (face x a)) N
  χ : Ray → PairCharacter N.parabolicData.parabolicPair
  trivial : ∀ t, (χ t).value.val = 1
  exponent : ∀ t X, (χ t).differential X =
    k * κ (F.H (SignedOrder.line x indices t)) X.val
  agree : ∀ t X, (χ t).differential (R.inc X) = (D.character ν ξ a t).differential X
  change : ∀ t d, Dominant (SignedOrder.line x indices t) d → Sorts x indices t d a →
    ∃ (N' : NormalizedData P.pairCoordinates Q) (R' : FlagRefinement (D.flag d) N' I)
      (ψ : PairCharacter N'.parabolicData.parabolicPair),
      N'.parabolicData.compact.coordinate = N.parabolicData.compact.coordinate ∧
      IsFlag P v (F.H (face (SignedOrder.line x indices t) d)) N' ∧
      ψ.value.val = 1 ∧
      (∀ X, ψ.differential X = k * κ (F.H (SignedOrder.line x indices t)) X.val) ∧
      ∀ X, ψ.differential (R'.inc X) = (D.character ν ξ d t).differential X

variable (P₀ : Planes m l x h) (H : BlockOrders x (moving l x h) a b)
  (R : ∀ d : Grade r, IsFlag P u (F.H d.val) (D.flag d))
  (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap)
  {f : C →ₐc[ℂ] B} (e : f.comp v = u)
  {k : ℂ} (hi : ∀ d t X, (D.character ν ξ d t).differential X =
    k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H (SignedOrder.line x (moving l x h) t)) X.val)
  (hd : ∀ y, (∀ p q, eigenvalue (face x a) p = eigenvalue (face x a) q ↔
       eigenvalue y p = eigenvalue y q) →
      ∃ N : NormalizedData P.pairCoordinates Q, IsFlag P v (F.H y) N)
  (hc : ∀ {N : NormalizedData P.pairCoordinates Q} {y : Fin r → ℝ}, IsFlag P v (F.H y) N →
    ∀ t, ∃ χ : PairCharacter N.parabolicData.parabolicPair, χ.value.val = 1 ∧
      ∀ X, χ.differential X =
        k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H (SignedOrder.line x (moving l x h) t)) X.val)

include R e ha hi hd hc H P₀ in
theorem common_inner : Nonempty (CommonInner F v k D ν ξ Q a x (I₀)) := by
  have h₀ (i : Fin r) (hi : x i = 0) : i ∉ I₀ := by
    intro h
    have hn := P₀.moving_nonzero h (le_refl (0 : ℝ))
    linarith
  have hdom := (H.supports P₀.nonneg).dominant P₀.nonneg h₀ H
  obtain ⟨N,S⟩ := hd (z₀) fun _ _ ↦ Iff.rfl
  obtain ⟨I,hI,⟨L⟩⟩ := F.induce_inside (R a) S hdom ha e
  choose χ hχ he using hc S
  refine ⟨I,N,L,S,χ,hχ,he,fun t X ↦ (he t (L.inc X)).trans (hi a t X).symm,?_⟩
  intro t d hD hS
  obtain ⟨N',S'⟩ := hd _ (face_fixed P₀ t a d)
  have hI' := F.same_inner (R a) (R d) S.centralizer (hS.zero P₀) hI
  obtain ⟨L'⟩ := F.nested (R d) S' hD.face ha e hI'
  obtain ⟨ψ,hψ,hp⟩ := hc S' t
  exact ⟨N',L',ψ,S'.compact.trans S.compact.symm,S',hψ,hp,fun X ↦
    (hp (L'.inc X)).trans (hi d t X).symm⟩

#print axioms common_inner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
