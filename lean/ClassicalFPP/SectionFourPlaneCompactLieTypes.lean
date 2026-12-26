import ClassicalFPP.SectionFourPlaneHighestWeight
import TauCeti.Algebra.Lie.Sl2.Standard

/-! The finite-dimensional compact Lie algebra type of degree `k`. -/

noncomputable section
open ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- For every `k`, the actual compact Lie algebra has an irreducible
representation of dimension `2k+1` with a primitive vector of weight `2k`.
The corresponding representation of the compact group is a separate assertion. -/
theorem exists_plane_compactLie_type (k : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule compactLie V) (_ : LieModule ℂ compactLie V) (v : V),
      Module.finrank ℂ V = 2 * k + 1 ∧
        LieModule.IsIrreducible ℂ compactLie V ∧
        compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)) := by
  obtain ⟨V, hV, hM, hR, hL, v, _, hI, hP⟩ :=
    TauCeti.exists_isIrreducible_hasPrimitiveVectorWith
      compact_sl2 compact_sl2_spans (2 * k)
  letI : AddCommGroup V := hV
  letI : Module ℂ V := hM
  letI : LieRingModule compactLie V := hR
  letI : LieModule ℂ compactLie V := hL
  letI : LieModule.IsIrreducible ℂ (compact_sl2.toLieSubalgebra ℂ) V :=
    (TauCeti.isIrreducible_iff_of_eq_top compact_sl2_spans).mpr hI
  refine ⟨V, hV, hM, hR, hL, v, ?_, hI, ?_⟩
  · simpa using (TauCeti.finrank_eq_of_hasPrimitiveVectorWith hP)
  · simpa using hP

end ClassicalFPP.SectionFour.RealPlane
