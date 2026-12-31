import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularIntegrals
import AlgebraicFPP.PrincipalPairEntries

noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)


local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

theorem Joint.singleton {F : SplitMatrices P r J} {a b : Grade r} {p q : Fin r ⊕ Fin r}
    (hw : Adjacent a b) (hs : Crosses a b p q) (hj : ax p = ax q)
    {β : (Fin r → ℝ) → ℝ} (h : F.Joint β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    ∀ l : Fin r, l ≠ ax p → β (Pi.single l 1) = 0 := by
  obtain ⟨u,v,huv,z,_,he⟩ := h.relative.crossed ha hb
  intro l hl
  have hz (i : Ix) (hi : ax i ≠ l) : w (Pi.single l 1) i = 0 := by
    rcases i with i|i <;> change i ≠ l at hi <;>
      simp [OrdinaryInduction.splitDiagonalWeights,Pi.single_apply,hi]
  have hn : ¬(l = ax u ∨ l = ax v) := by
    rw [← hw _ _ _ _ hs huv l,←hj]
    exact fun hh ↦ hl (hh.elim id id)
  rw [he,hz u (fun h' ↦ hn (.inl h'.symm)),hz v (fun h' ↦ hn (.inr h'.symm)),
    sub_self,mul_zero]

theorem no_short {a b : Grade r} {p q : Fin r ⊕ Fin r}
    (R : PairedLines (Fin r) J) (hfull : ∀ t, ∃ i, t = R.u i ∨ t = R.v i)
    (hd : ∀ X j, (F.L X) j j = 0) (hR : ∀ i, F.L (F.axis i) = R.axis i)
    (hw : Adjacent a b) (hs : Crosses a b p q) (hj : ax p = ax q)
    {β : (Fin r → ℝ) → ℝ} (h : F.Joint β) (ha : 0 < β a.val) (hb : β b.val < 0) :
    False := by
  have hz := h.singleton hw hs hj ha hb
  have hn : β (Pi.single (ax p) 1) ≠ 0 := by
    intro he
    have e (l : Fin r) : vectorOf β l = 0 := by
      by_cases h₀ : l = ax p
      · subst l
        exact he
      exact hz _ h₀
    rw [←h.evaluate] at ha
    simp [e] at ha
  obtain ⟨X,hX,hβ⟩ := h
  have ht (l : Fin r) : ⁅R.axis l,F.L X⁆ = (β (Pi.single l 1):ℂ) • F.L X := by
    rw [←hR,←F.L.map_lie,axis,hβ,map_smul]
  apply hX
  apply F.faithful
  rw [map_zero]
  exact R.no_single hfull (hd X) (fun l hl ↦ by rw [ht,hz _ hl,Complex.ofReal_zero,zero_smul])
    (Complex.ofReal_ne_zero.mpr hn) (ht (ax p))

#print axioms no_short
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
