import ClassicalFPP.SectionSevenDefiningRow

/-! The two placements of the defining factor in the compact
tensor of Lemma 7.1 when the whole grading vanishes. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀


open ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}

/-- The target of Clifford multiplication on one row with
the defining module tensored onto the other. The second
component of the tensor is the external product of spin types. -/
inductive SpinTensor (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (α : Weight a) (β : Weight b) (ε δ : ℕ) (leftOK rightOK : Prop) : (CompactType A₀ → Prop) → Prop where
  | left (hs : leftOK)
      (c : RationalRepresentation A₀ (RowSpace ε a))
      (hc : DefiningRow (fun i ↦ e (.inl i)) c)
      (σ : CompactType A₀) (z : Fin b → ℤ) (hz : CliffordRow δ β z)
      (hσ : D.IsHighestWeight σ (shiftedRows e (fun i ↦ α i) z)) :
      SpinTensor e α β ε δ leftOK rightOK (fun τ ↦ τ.Occurs (compactTensor c σ))
  | right (hs : rightOK)
      (c : RationalRepresentation A₀ (RowSpace δ b))
      (hc : DefiningRow (fun j ↦ e (.inr j)) c)
      (σ : CompactType A₀) (w : Fin a → ℤ) (hw : CliffordRow ε α w)
      (hσ : D.IsHighestWeight σ (shiftedRows e w (fun j ↦ β j))) :
      SpinTensor e α β ε δ leftOK rightOK (fun τ ↦ τ.Occurs (compactTensor c σ))

include C in
/-- The tensor on two full rows of halves. The restrictions on
the placement of the defining factor can also depend on the two
exterior strings. -/
theorem SpinTensor.constituents {allowed : CompactType A₀ → Prop} {L R : Prop}
    (T : SpinTensor e α β ε δ L R allowed) (he : ε ≤ 1) (hd : δ ≤ 1)
    (ha : ∀ i, α i = 0) (hb : ∀ j, β j = 0)
    (hdom : ∀ w z, D.IsHighestWeight ν (shiftedRows e w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
    (hν : allowed ν) :
    ∃ w z, ((L ∧ VectorRow ε α a w ∧ CliffordRow δ β z) ∨
      (R ∧ CliffordRow ε α w ∧ VectorRow δ β b z)) ∧
      D.IsHighestWeight ν (shiftedRows e w z) := by
  cases T with
  | left hs c hc σ z hcl hσ =>
    obtain ⟨s,h⟩ := defining_constituent C hc hσ hν
    rw [shiftedRows_add_left] at h
    exact ⟨addAxis α s,z,.inl ⟨hs,full_vector_row he ha s (hdom _ _ h).1,hcl⟩,h⟩
  | right hs c hc σ w hcl hσ =>
    obtain ⟨s,h⟩ := defining_constituent C hc hσ hν
    rw [shiftedRows_add_right] at h
    exact ⟨w,addAxis β s,.inr ⟨hs,hcl,full_vector_row hd hb s (hdom _ _ h).2⟩,h⟩

/-- In the whole-group case the original rows decide the placement. -/
abbrev LineTensor (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (α : Weight a) (β : Weight b) (ε δ : ℕ) :=
  SpinTensor e α β ε δ (Shorter α β ε δ) (Shorter β α δ ε)

include C in
/-- In either placement the highest weight of every constituent
has the prescribed row change. -/
theorem LineTensor.rows {allowed : CompactType A₀ → Prop}
    (T : LineTensor e α β ε δ allowed) (he : ε ≤ 1) (hd : δ ≤ 1)
    (ha : Antitone α) (hb : Antitone β) (hz : ∀ i, contents α β ε δ i = 0)
    (hdom : ∀ w z, D.IsHighestWeight ν (shiftedRows e w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
    (hν : allowed ν) :
    ∃ w z, LineRows α β ε δ w z ∧ D.IsHighestWeight ν (shiftedRows e w z) := by
  obtain ⟨h₀,h₁⟩ := full_spin_row ha hb he hd (fun i ↦ hz (.inl (.inl i)))
  obtain ⟨h₂,h₃⟩ := full_spin_row hb ha hd he (fun j ↦ hz (.inl (.inr j)))
  obtain ⟨w,z,h,hwt⟩ := SpinTensor.constituents C T he hd h₀ h₂ hdom hν
  refine ⟨w,z,?_,hwt⟩
  rwa [LineRows,h₁,h₃]

end ClassicalFPP.SectionSeven
