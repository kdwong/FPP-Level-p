import AlgebraicFPP.Symplectic.QuaternionicRowSwapAdjoint
import AlgebraicFPP.Symplectic.QuaternionicRowSwapAxes
import AlgebraicFPP.Symplectic.QuaternionicExchangeGeometry
import AlgebraicFPP.Symplectic.QuaternionicRows

/-! The real pair isomorphism for an exchange of the two complete rows. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour ClassicalFPP.SectionTen
open scoped TensorProduct Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.RowSwap

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I[" p "," q "]" => Fin p ⊕ Fin q
local notation "Idx[" p "," q "]" => (I[p,q]) ⊕ (I[p,q])
local notation "ε[" p "," q "]" => signaturePlaneSign (Fin p) (Fin q)
local notation "E[" p "," q "]" => quaternionicSymplecticComplexification (ε[p,q])
  (signaturePlaneSign_square _ _)
local notation "g[" p "," q "]" => quaternionicSymplecticRealLie (ε[p,q])
local notation "G[" p "," q "]" => ℂ ⊗[ℝ] g[p,q]
local notation "e" => Equiv.sumComm (Fin q) (Fin p)
local notation "σ" => symplecticCoordinateReindex (S := ℂ) (e)

open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "B[" p "]" => quaternionicCompactCoordinateAlgebra p
local notation "A[" p "," q "]" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "C[" p "," q "]" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)
local notation "Φ" => coordinateSwap (B[p]) (B[q])

set_option maxHeartbeats 2500000
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

/-- The anti-isometry of the defining Hermitian spaces induces an
isomorphism of the real pairs, including all the labelled Cartan axes. -/
def axes : AxisIsomorphism (e) where
  coordinate := Φ
  lie := RowSwap.lie p q
  full := ⟨tangent p q,fun k x ↦ adjoint p q (toConv k) x⟩
  realLie := real_lie p q
  realGroup := coordinateSwap_real (B[p]) (B[q])
  entry := RowSwap.entry p q
  axis := RowSwap.axis p q

end ClassicalFPP.SectionFive.RowSwap

namespace ClassicalFPP.SectionFive

/-- An increasing surjection in each of the exchanged rows is the
canonical permutation of the two rows. -/
theorem RowAxes.exchanged {p q r t : ℕ} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
    (he : RowAxes true e) (hs : Function.Surjective e) : Nonempty (AxisIsomorphism e) := by
  simp only [RowAxes, ↓reduceIte] at he
  obtain ⟨a,b,ha,hb,rfl⟩ := he
  have sa : Function.Surjective a := by
    intro i
    obtain ⟨j,h⟩ := hs (.inr i)
    cases j with
    | inl j => exact ⟨j, Sum.inr.inj h⟩
    | inr j => cases h
  have sb : Function.Surjective b := by
    intro i
    obtain ⟨j,h⟩ := hs (.inl i)
    cases j with
    | inl j => cases h
    | inr j => exact ⟨j, Sum.inl.inj h⟩
  have er : r = q := by
    simpa using Fintype.card_congr (Equiv.ofBijective a ⟨ha.injective,sa⟩)
  have et : t = p := by
    simpa using Fintype.card_congr (Equiv.ofBijective b ⟨hb.injective,sb⟩)
  subst r
  subst t
  rw [ha.eq_id,hb.eq_id]
  have perm : (Sum.elim (Sum.inr ∘ (id : Fin q → Fin q)) (Sum.inl ∘ (id : Fin p → Fin p)) :
      Fin q ⊕ Fin p → Fin p ⊕ Fin q) =
      (Equiv.sumComm (Fin q) (Fin p) : Fin q ⊕ Fin p → Fin p ⊕ Fin q) := by
    funext i
    cases i <;> rfl
  rw [perm]
  exact ⟨RowSwap.axes p q⟩

end ClassicalFPP.SectionFive
