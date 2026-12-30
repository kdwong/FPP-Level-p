import AlgebraicFPP.UnitaryNeighborIsotypic
import AlgebraicFPP.UnitarySinglePositive
import AlgebraicFPP.Symplectic.UnitaryPieri

/-! The directional witness for a one-block unitary datum. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)

/-- The sign supplied by the matrix recurrence belongs to the
prescribed compact type and to the prescribed direction. -/
theorem single_direction (std : C.IsStandard)
    (hd : d.IsValid) (h : d.length = 1) (k : Fin d.length)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hx : d.ParallelogramExponents k) (ε : UnitaryDirection)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ho : ((d.block k).orientationOffset : ℂ) * sourceSign ε = 1/2 - (a : ℂ))
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hp : F.PositiveOn d H d.lowestWeight) (i : Fin p) (j : Fin q)
    (he : d.lowestWeight.DirectionalStrict ε i j) :
    F.DirectionalWitness d H ε i j := by
  have hτ := C.directional_pieri std.1.1 std.2.1 d.lowestWeight hd.2.2.2.2.2.2 ε i j he
  refine ⟨?_,hτ⟩
  obtain ⟨_,hν,_⟩ := hτ
  obtain ⟨v,hv,hv'⟩ := single_positive_line std.1 hd h H hp
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨t,ht,l,m,hn⟩ := Q.single_block_negative k hd h hb hx (sourceSign_sq ε)
    ha ha' ho hQ hv H hv'
  exact ⟨hν,t l m,Q.single_neighbor_mem k std.1 hd h hb (Nat.zero_lt_of_lt i.isLt)
    (Nat.zero_lt_of_lt j.isLt) ε i j hν ht l m,hn⟩

theorem single_sizes (hd : d.IsValid) (h : d.length = 1) (k : Fin d.length)
    (hb : (d.block k).topSize = (d.block k).bottomSize) :
    0 < p ∧ 0 < q := by
  have hn := (hd.1 k).1
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  have ht := hd.2.2.1 k
  have hu := hd.2.2.2.1 k
  have h₁ (i : Fin p) : d.topBlock i = k := Subsingleton.elim _ _
  have h₂ (i : Fin q) : d.bottomBlock i = k := Subsingleton.elim _ _
  simp [h₁] at ht
  simp [h₂] at hu
  omega

end UnitaryMatrixCoordinates

end ClassicalFPP
