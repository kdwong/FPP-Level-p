import ClassicalFPP.SectionSixOrthogonalForm

/-! Changing the last orientation and rotating an orthogonal weight basis. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}

variable {s δ : ℕ} {neg : Bool} {ρ : Representation ℂ K V}
  {D : CompactWeightData P} {e : Fin s → Dual ℂ D.h} {X : RationalAction κ ρ}

namespace VectorIndex

def turn (δ : ℕ) (neg : Bool) : VectorIndex s δ → VectorIndex s δ
  | .inl i => if δ = 0 ∧ i.val + 1 = s ∧ neg then .inr (.inl i) else .inl i
  | .inr (.inl i) => if δ = 0 ∧ i.val + 1 = s ∧ neg then .inl i else .inr (.inl i)
  | .inr (.inr i) => .inr (.inr i)

def orientation (s δ : ℕ) (neg : Bool) : Equiv.Perm (VectorIndex s δ) :=
  Function.Involutive.toPerm (turn δ neg) (by
    rintro (i | i | i) <;> simp only [turn] <;> split_ifs <;> simp_all)

theorem turn_value (z : Fin s → ℂ) (δ : ℕ) (neg : Bool) (i : VectorIndex s δ) :
    orientedValue z δ false (turn δ neg i) = orientedValue z δ neg i := by
  rcases i with i | i | i <;> simp [turn, endSign, orientedValue]
  all_goals split_ifs <;> simp

def scale (c : ℂˣ) : VectorIndex s δ → ℂˣ
  | .inr (.inr _) => c
  | _ => 1

end VectorIndex

/-- A diagonal basis for the standard orientation of a compact row. -/
structure RowBasis (P : CartanPair A g) {D : CompactWeightData P} (e : Fin s → Dual ℂ D.h)
    (δ : ℕ) {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
    {ρ : Representation ℂ K V} (X : RationalAction κ ρ) where
  b : Basis (VectorIndex s δ) ℂ V
  diagonal : ∀ (T : D.h) j, compactRationalLieAction P X.action T.val (b j) =
    orientedValue (fun i ↦ e i T) δ false j • b j

namespace RowBasis
variable (B : RowBasis P e δ X)

def rotateBasis (k : K) (neg : Bool) (c : ℂˣ) : Basis (VectorIndex s δ) ℂ V :=
  (((B.b.reindex (VectorIndex.orientation s δ neg)).unitsSMul
    (VectorIndex.scale c)).map (compactEquiv ρ k).symm)

theorem rotateBasis_apply (k : K) (neg : Bool) (c : ℂˣ) (j : VectorIndex s δ) :
    ρ k (B.rotateBasis k neg c j) =
      (VectorIndex.scale c j : ℂ) • B.b (VectorIndex.turn δ neg j) := by
  rw [rotateBasis, Basis.map_apply, Basis.unitsSMul_apply, Basis.reindex_apply]
  exact (compactEquiv ρ k).apply_symm_apply _

def oriented (Q : OrthogonalForm ρ)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (ord : RowOrder D.positiveElement e) (k : K) (neg : Bool) (c : ℂˣ) :
    OrthogonalWeightBasis (X.conjugate P k) e δ neg :=
  Q.weightBasis X hs k ord neg (B.rotateBasis k neg c) (by
    intro T j
    apply (compactEquiv ρ k).injective
    change (compactEquiv ρ k) ((compactEquiv ρ k).symm
      (compactRationalLieAction P X.action T.val (ρ k (B.rotateBasis k neg c j)))) =
      ρ k (_ • B.rotateBasis k neg c j)
    rw [LinearEquiv.apply_symm_apply, map_smul, B.rotateBasis_apply, map_smul,
      B.diagonal, VectorIndex.turn_value, smul_comm])

end RowBasis
end ClassicalFPP.SectionSix
