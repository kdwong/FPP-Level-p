import AlgebraicFPP.StarLemma81
import ClassicalFPP.SectionEightSplitInducedHermitian

/-! Hermiticity of the determinant constituent from the normalized intertwiner. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- The determinant constituent admits a nondegenerate invariant
Hermitian form which is positive on the distinguished compact line.
The real ordered parameter may be singular. -/
theorem star_determinant_hermitian (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x))) :
    ∃ H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X H ∧
      ∀ v : μ.isotypic (Y).coaction, v.val ≠ 0 → 0 < (H v v).re := by
  have W := determinant_longest (n := n) (by omega) ht
  obtain ⟨j,hj,hjt⟩ : ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ j*t ≤ 0 := by
    by_cases h : t ≤ 0
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; omega⟩
  obtain ⟨τ,_,_,b,η,e,hb,hη,he⟩ := C.determinant_exterior hd K.algebraicPoints hK
    (by omega) ht hw hj hjt
  have hj' : (j:ℝ) = 1 ∨ (j:ℝ) = -1 := by rcases hj with rfl|rfl <;> simp
  have h₀ : ((twist₀ : ℝ) : ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
  have hc := cartan_character_reduction P η (C.invariant_extension hd T hδ) K.linearlyReductive
  refine C.split_induced_hermitian hd T hδ K.algebraicPoints hK K hP hr (twist₀) η ?_
    (W.toRetains.character_dimension C K.algebraicPoints hK hw) b hb (j:ℝ) hj' e he
    W.twist_bound hx hn hc ?_ hX hχ ((μ.occurs_iff_containsType (Y)).mp ho)
  · rw [h₀]
    exact hη
  intro Z G hG
  rw [h₀] at hG
  exact T.ordinary_infinitesimal_character hd hδ ((t:ℂ)/2) x hK hG

end ClassicalFPP.ABPTV
