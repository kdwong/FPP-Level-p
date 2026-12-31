import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalPositivePairs

/-! The orientation convention for the two possible orders of the rows. -/
noncomputable section
open Matrix Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 410000

namespace ClassicalFPP.SectionSeven.Axes.RealFrame
open SectionSix.AxisOrder
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {c d : ℕ} (f : RealFrame L R (c+d) c)
local notation "J" => L ⊕ R

def orderedPairs : Fin c ⊕ Fin c ↪ Fin (c+d) ⊕ Fin c :=
  match f with
  | .first _ _ => (Equiv.sumComm (Fin c) (Fin c)).toEmbedding.trans (splitPairs c d)
  | .second _ _ => splitPairs c d

def pairedMatrix (i : Fin c) : Matrix (J) (J) ℂ :=
  symmetricUnit (f.axis (.inl (firstAxes c d i))) (f.axis (.inr i))

theorem normalized_paired (u : Equiv.Perm (Fin (c+d))) (i : Fin c) :
    normalized ((f.reorder u).pairedMatrix i) =
      Complex.I • skewUnit ((f.reorder u).axis (f.orderedPairs (.inl i)))
        ((f.reorder u).axis (f.orderedPairs (.inr i))) := by
  cases f with
  | first v w => exact normalized_symmetric _ _
  | second v w =>
    change normalized (symmetricUnit (.inr (v (u (firstAxes c d i)))) (.inl (w i))) = _
    rw [symmetricUnit,add_comm]
    exact normalized_symmetric _ _

theorem paired_conjugation (hn : 1 < c+d)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ξ : Dual ℂ V) (A : V → Matrix (J) (J) ℂ) (x : Fin c → ℝ)
    (e : Fin c ⊕ Fin c ↪ (J))
    (h : ∀ i, ∃ H, ξ H = (x i : ℂ) ∧ normalized (A H) =
      Complex.I • skewUnit (e (.inl i)) (e (.inr i))) :
    ∃ (u : Equiv.Perm (Fin (c+d))) (p : Equiv.Perm (J)), Equiv.Perm.sign p = 1 ∧
      ∀ i, ∃ H, ξ H = (x i : ℂ) ∧
        normalized (A H) = (normalized ((f.reorder u).pairedMatrix i)).submatrix p p := by
  obtain ⟨u,p,hp,he⟩ := even_matching f hn e f.orderedPairs
  refine ⟨u,p,hp,fun i ↦ ?_⟩
  obtain ⟨H,hH,hA⟩ := h i
  refine ⟨H,hH,?_⟩
  rw [normalized_paired,← he,← he,transport_skew,hA]

#print axioms paired_conjugation
end ClassicalFPP.SectionSeven.Axes.RealFrame
