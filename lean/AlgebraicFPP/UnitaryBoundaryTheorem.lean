import AlgebraicFPP.UnitaryAtEnds
import ClassicalFPP.SectionThreeUnitary

/-! Theorem 3.2 from the sign calculation in the selected representation. -/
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
open UnitaryBlockDatum UnitaryRows
variable {a b : Fin d.length} {r : Bool}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}

theorem balanced_at_ends (std : C.IsStandard)
    (hd : d.IsValid) (hp : F.PositiveOn d H d.lowestWeight)
    (fit : Fits (d.block a) r) (free : d.Free a a r)
    (all : ∀ i, 1/2 < (d.block a).exponent i) : F.AtEnds d H a a r :=
  negative_at_ends std hd hp le_rfl (d.flat_single a r) free (paired_of_fits (hd.1 a) fit)
    (balanced_parameter hd fit all)

/-- The interval may end in the middle of the full datum. Only the
content of its last block needs an upper bound. -/
theorem crossing_at_ends (std : C.IsStandard)
    (hd : d.IsValid) (hp : F.PositiveOn d H d.lowestWeight)
    {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h) (low : (d.block b).content ≤ ℓ)
    (ab : a ≤ b) (reach : d.Reaches a h) (flat : d.Flat a b r) (free : d.Free a b r)
    (stop : ∀ k, a < k → k ≤ b → ¬d.Reaches k h) : F.AtEnds d H a b r :=
  negative_at_ends std hd hp ab flat free (paired_of_reaches reach)
    (crossing_parameter hd gap low ab r reach stop)

theorem prescribed_of_standard (std : C.IsStandard) : F.PrescribedExteriorBoundaryStatement := by
  intro d k ε H ℓ h hd _ _ _ hp gap low reach free
  obtain ⟨r,rfl⟩ := exists_direction ε
  obtain ⟨a,b,ka,ab,ha,flat,ok,stop⟩ :=
    d.exterior_interval hd reach (d.strictBelow_of_lower hd r free)
  obtain ⟨i,j,dir,strict,neg⟩ :=
    crossing_at_ends std hd hp gap (low b) ab ha (d.flat_tail ka flat) ok stop
  exact ⟨a,b,i,j,ka,ab,ha,d.semispherical_of_flat (ka.trans ab) flat,dir,strict,neg⟩

theorem exterior_of_standard (std : C.IsStandard) : F.ExteriorBoundaryStatement := by
  rintro d H ℓ h hd hc hn hl hp gap low ⟨k,hk⟩
  obtain ⟨ε,free⟩ := d.some_lower hd (paired_of_reaches hk)
  obtain ⟨a,b,i,j,ka,ab,ha,⟨_,flat⟩,rest⟩ :=
    prescribed_of_standard std d k ε H ℓ h hd hc hn hl hp gap low hk free
  refine ⟨a,b,ε,i,j,ha,ab,⟨ab,?_⟩,rest⟩
  cases ε <;> exact fun i j hi hi' hj hj' ↦ flat i j (ka.trans hi) hi' (ka.trans hj) hj'

theorem interior_of_standard (std : C.IsStandard) : F.InteriorBoundaryStatement := by
  intro d k H ℓ h hd _ _ _ hp gap lo hi
  obtain ⟨t,r,adj,lt,th,ok,free⟩ := d.interior_block hd gap lo hi
  obtain ⟨i,j,dir,strict,neg⟩ :=
    balanced_at_ends std hd hp ok free (d.interior_exponents hd gap lt th)
  refine ⟨t,direction r,i,j,adj,lt,th,?_,?_,strict,neg⟩ <;>
    cases r <;> first | exact dir.1 | exact dir.2

theorem inward_of_standard (std : C.IsStandard) : F.ParallelogramInwardStatement := by
  intro d k H hd one shape _ _ hp exp
  have ok : Fits (d.block k) false := Or.inr shape
  have pos := paired_of_fits (hd.1 k) ok
  obtain ⟨i,j,_,strict,neg⟩ := negative_at_ends std hd hp le_rfl (d.flat_single k false)
    (d.free_single one pos false) pos (parallelogram_parameter hd ok exp)
  exact ⟨i,j,d.single_last one strict.1,d.single_first one strict.2,neg⟩

/-- The four assertions of Theorem 3.2 for the standard realization. -/
theorem theorem32_of_standard (std : C.IsStandard) : F.Theorem32Statement :=
  ⟨inward_of_standard std,interior_of_standard std,exterior_of_standard std,
    prescribed_of_standard std⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
