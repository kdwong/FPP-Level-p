import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalFrame
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreBasis

/-! The actual inducing line coordinates are precisely the canonical positive defining coordinates. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m

/-- The original paired defining split vector has exactly its two
positive canonical line coordinates, with every other coordinate zero. -/
theorem quaternionicResidualSplitVector_canonical (z : ℂ × ℂ) :
    (F) (quaternionicResidualSplitVector s m i z) =
      Pi.single (.inl (.inr (.inl i))) z.1 + Pi.single (.inl (.inr (.inr i))) z.2 := by
  have htail (j : Fin m) : j.natAdd s ≠ i.castAdd m := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  let u : Fin s ⊕ Fin s → ℂ := Sum.elim (Pi.single i z.1) (Pi.single i z.2)
  have hC : quaternionicOrdinaryDefiningBlockCoordinates s m
      (quaternionicResidualSplitVector s m i z) =
        (u, (0 : Fin m ⊕ Fin m → ℂ), quaternionicOrdinaryLineSign s u) := by
    apply Prod.ext
    · ext (j | j) <;>
        simp [quaternionicOrdinaryDefiningBlockCoordinates_apply,
          quaternionicResidualSplitVector, u, Pi.single_apply, Fin.castAdd_inj, eq_comm]
    · apply Prod.ext
      · ext (j | j) <;>
          simp [quaternionicOrdinaryDefiningBlockCoordinates_apply,
            quaternionicResidualSplitVector, Pi.single_apply, htail, Ne.symm]
      · ext (j | j) <;> by_cases hij : i = j <;>
          simp [quaternionicOrdinaryDefiningBlockCoordinates_apply,
            quaternionicResidualSplitVector, quaternionicOrdinaryLineSign, u, Pi.single_apply, hij, eq_comm]
  have hE : quaternionicOrdinaryEigenCoordinates s m
      (quaternionicResidualSplitVector s m i z) = (u, (0 : Fin m ⊕ Fin m → ℂ), 0) := by
    change pairedSplitEigenCoordinates (quaternionicOrdinaryLineSign s)
      (quaternionicOrdinaryLineSign_involutive s)
        (quaternionicOrdinaryDefiningBlockCoordinates s m
          (quaternionicResidualSplitVector s m i z)) = _
    rw [hC]
    change ((1 / 2 : ℂ) • (u + quaternionicOrdinaryLineSign s
      (quaternionicOrdinaryLineSign s u)), 0,
        u - quaternionicOrdinaryLineSign s (quaternionicOrdinaryLineSign s u)) = _
    rw [quaternionicOrdinaryLineSign_involutive]
    apply Prod.ext
    · module
    · exact Prod.ext rfl (sub_self u)
  change quaternionicOrdinaryCanonicalTupleCoordinates s m
    (quaternionicOrdinaryEigenCoordinates s m (quaternionicResidualSplitVector s m i z)) = _
  rw [hE]
  ext ((j | (j | j)) | (j | (j | j))) <;>
    simp [quaternionicOrdinaryCanonicalTupleCoordinates, u, Pi.single_apply, eq_comm]

/-- For every nonzero separated split line, the actual defining coefficient
is its prescribed two-coordinate positive subspace in the canonical frame. -/
theorem quaternionicResidualOrdinaryFibreCoordinates_canonical_vector
    (r : Fin s → ℝ) (hi : r i ≠ 0) (hreg : Function.Injective (fun j ↦ r j ^ 2))
    (v : (quaternionicResidualOrdinaryFibreDefiningModule s m r (r i)).V) :
    (F) v.val = Pi.single (.inl (.inr (.inl i)))
        ((quaternionicResidualOrdinaryFibreCoordinates s m r i hi hreg) v).1 +
      Pi.single (.inl (.inr (.inr i)))
        ((quaternionicResidualOrdinaryFibreCoordinates s m r i hi hreg) v).2 := by
  let e := quaternionicResidualOrdinaryFibreCoordinates s m r i hi hreg
  have hv := quaternionicResidualOrdinaryFibreCoordinates_symm_val s m r i hi hreg (e v)
  have he : (e.symm (e v)).val = v.val :=
    congrArg (fun w : (quaternionicResidualOrdinaryFibreDefiningModule s m r (r i)).V ↦ w.val)
      (e.symm_apply_apply v)
  exact (congrArg (fun w ↦ (F) w) (he.symm.trans hv)).trans
    (quaternionicResidualSplitVector_canonical s m i (e v))

/-- The actual inducing line is precisely the two-coordinate positive
line subspace for the fixed regular split element. -/
theorem quaternionicResidualRegularFibreCoordinates_canonical_vector (v : (U).V) :
    (F) v.val = Pi.single (.inl (.inr (.inl i))) ((E) v).1 +
      Pi.single (.inl (.inr (.inr i))) ((E) v).2 := by
  simpa only [quaternionicResidualRegularFibreCoordinates] using
    quaternionicResidualOrdinaryFibreCoordinates_canonical_vector s m i d
      (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
      (quaternionicResidualRegularParameters_square_injective s) v

private theorem pair_coordinates {ι : Type} [DecidableEq ι] (a b : ι)
    (hne : a ≠ b) (x : ι → ℂ) (y : ℂ × ℂ)
    (h : x = Pi.single a y.1 + Pi.single b y.2) :
    (x a, x b) = y := by
  rw [h]
  simp [Pi.single_apply, hne, Ne.symm hne]

/-- The actual two defining coordinates of each inducing coefficient
are the two positive axes in the prescribed canonical symplectic frame. -/
theorem quaternionicResidualRegularFibreCoordinates_canonical (v : (U).V) :
    ((F) v.val (.inl (.inr (.inl i))), (F) v.val (.inl (.inr (.inr i)))) = (E) v := by
  exact pair_coordinates _ _ (by simp) ((F) v.val) ((E) v)
    (quaternionicResidualRegularFibreCoordinates_canonical_vector s m i v)

end ClassicalFPP.SectionFive
