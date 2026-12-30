import AlgebraicFPP.Symplectic.QuaternionicPartitionLie
import AlgebraicFPP.Symplectic.QuaternionicRowSwapAxes

/-! Image of each diagonal Cartan axis in the two symplectic summands. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)

namespace AxisPartition
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)
local notation "b[" a "," b "]" => originalQuaternionicCompactCartanBasis a b
local notation "x[" a "," b "]" => fun i ↦ (b[a,b] i).val.val

theorem axis_grade (i : I[p,q]) :
    (E[p,q] ((x[p,q]) i)).val = grade (Pi.single i 1) := by
  change (E[p,q] (b[p,q] i).val.val).val = _
  rw [RowSwap.axis_diagonal]
  have hs : (fun k ↦ (((Pi.single i (1 : ℝ) : I[p,q] → ℝ) k) : ℂ)) =
      (Pi.single i (1 : ℂ) : I[p,q] → ℂ) := by
    funext k
    by_cases h : k = i <;> simp [h, Pi.single_apply]
  rw [← hs]
  exact symplecticLevi_diagonal_matrix _

theorem first_axis (i : I[r,t]) :
    d.join ((x[r,t]) i,0) = (x[p,q]) (e i) := by
  have h₁ : (Pi.single (e i) (1 : ℝ)) ∘ d.equiv ∘ Sum.inl = Pi.single i 1 := by
    rw [← d.first i]
    funext k
    simp [Pi.single_apply]
  have h₂ : (Pi.single (e i) (1 : ℝ)) ∘ d.equiv ∘ Sum.inr = (0 : I[u,v] → ℝ) := by
    rw [← d.first i]
    funext k
    simp [Pi.single_apply]
  apply (E[p,q]).injective
  change (E[p,q]) (d.join ((x[r,t]) i,0)) = (E[p,q]) ((x[p,q]) (e i))
  apply Subtype.ext
  apply (blocks d.equiv ℂ).injective
  rw [d.join_blocks,axis_grade,axis_grade,blocks_grade,h₁,h₂,grade_zero,map_zero] <;> rfl

theorem second_axis (i : I[u,v]) :
    d.join (0,(x[u,v]) i) = (x[p,q]) (d.equiv (.inr i)) := by
  have h₁ : (Pi.single (d.equiv (.inr i)) (1 : ℝ)) ∘ d.equiv ∘ Sum.inl =
      (0 : I[r,t] → ℝ) := by
    funext k
    simp [Pi.single_apply]
  have h₂ : (Pi.single (d.equiv (.inr i)) (1 : ℝ)) ∘ d.equiv ∘ Sum.inr = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply]
  apply (E[p,q]).injective
  change (E[p,q]) (d.join (0,(x[u,v]) i)) = (E[p,q]) ((x[p,q]) (d.equiv (.inr i)))
  apply Subtype.ext
  apply (blocks d.equiv ℂ).injective
  rw [d.join_blocks,axis_grade,axis_grade,blocks_grade,h₁,h₂,grade_zero,map_zero] <;> rfl

theorem outside {i : I[p,q]} (hi : i ∉ Set.range e) :
    ∃ a : G[u,v], d.join (0,a) = (x[p,q]) i := by
  obtain ⟨k|k,rfl⟩ := d.equiv.surjective i
  · exact (hi ⟨k,(d.first k).symm⟩).elim
  · exact ⟨_,d.second_axis k⟩

end AxisPartition
end ClassicalFPP.SectionFive
