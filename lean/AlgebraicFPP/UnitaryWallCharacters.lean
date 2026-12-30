import AlgebraicFPP.Symplectic.UnitaryTemperedPacket

/-! The finite set of joint characters on the singular blocks. -/
noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- An orientation on the singular parallelograms, extended by the
original orientation elsewhere. -/
def wallExtension (t : d.Wall → Bool) (j : Fin d.length) : Bool :=
  if h : (d.block j).IsParallelogram ∧ ∃ i, (d.block j).exponent i = 0 then t ⟨j,h⟩ else false

@[simp] theorem wallExtension_apply (t : d.Wall → Bool) (k : d.Wall) :
    d.wallExtension t k.val = t k := by
  rw [wallExtension,dif_pos k.property]

/-- The restriction to the singular coordinates. -/
def atWalls (s : Fin d.length → Bool) (k : d.Wall) : Bool := s k.val

/-- Character of the generator at a wall on the indicated summand. -/
def wallScalar (k : d.Wall) (t : d.Wall → Bool) : ℂ :=
  WallReflection.eigenvalue ((d.orient (d.wallExtension t)).block k.val).shape

theorem wallScalar_atWalls (k : d.Wall) (s : Fin d.length → Bool) :
    d.wallScalar k (d.atWalls s) =
      WallReflection.eigenvalue ((d.orient s).block k.val).shape := by
  simp only [wallScalar,orient,wallExtension_apply,atWalls]

/-- The angular characters separate all choices of the singular
orientations. -/
theorem wallScalar_separates (s t : d.Wall → Bool) (hn : s ≠ t) :
    ∃ k, d.wallScalar k s ≠ d.wallScalar k t := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have h := WallReflection.reversed (d.block k.val) k.property.1
  refine ⟨k,?_⟩
  cases hs : s k <;> cases ht : t k <;>
    simp only [wallScalar,orient,wallExtension_apply,hs,ht,Bool.false_eq_true,
      if_false,if_true] at hk ⊢
  · exact (hk rfl).elim
  · exact h
  · exact Ne.symm h
  exact (hk rfl).elim

end UnitaryBlockDatum

end ClassicalFPP
