import AlgebraicFPP.Symplectic.PieriProductHighest
import AlgebraicFPP.Symplectic.PieriFactors
import AlgebraicFPP.Symplectic.PieriAssembly
import ClassicalFPP.SectionThreeUnitaryLocal
import ClassicalFPP.UnitaryBlockCharacters

/-! The directional Pieri rule for the two compact rows of U(p,q). -/

noncomputable section
open ClassicalFPP.UnitaryPieri
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates

variable {A₀ 𝔤 : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) 𝔤} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

/-- A strict change by one box on each of the two compact rows is a
constituent of the prescribed tangent tensor. Only the compact highest
weights and the two off-diagonal matrix actions are used. -/
theorem directional_pieri
    (types : ∀ μ hμ, C.compact.HasHighestWeight (F.compactType μ hμ) μ)
    (tan : C.HasStandardTangentRepresentations)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) (h : μ.DirectionalStrict ε i j) :
    F.IsDirectionalNeighbor μ (μ.shift ε i j) ε := by
  obtain ⟨a,b,ha,hb,rfl⟩ := integral_rows hμ
  obtain ⟨S⟩ := factors_exist C.compact (F.compactType (rows a b) hμ)
  obtain ⟨hSL,hSR⟩ := S.highest (types _ hμ)
  cases ε with
  | plus =>
    rw [shift_plus]
    have hi := up_dominant ha (i := i) h.1
    have hj := down_dominant hb (i := j) h.2
    have hν := dominant_rows hi hj
    refine ⟨hμ,hν,?_⟩
    obtain ⟨T⟩ := factors_exist C.compact (F.compactType _ hν)
    obtain ⟨hTL,hTR⟩ := T.highest (types _ hν)
    obtain ⟨E,hE⟩ := plus_tangent tan
    exact assemble S T hE (up_occurs i ha hi hSL hTL) (down_occurs j hb hj hSR hTR)
  | minus =>
    rw [shift_minus]
    have hi := down_dominant ha (i := i) h.1
    have hj := up_dominant hb (i := j) h.2
    have hν := dominant_rows hi hj
    refine ⟨hμ,hν,?_⟩
    obtain ⟨T⟩ := factors_exist C.compact (F.compactType _ hν)
    obtain ⟨hTL,hTR⟩ := T.highest (types _ hν)
    obtain ⟨E,hE⟩ := minus_tangent tan
    exact assemble S T hE (down_occurs i ha hi hSL hTL) (up_occurs j hb hj hSR hTR)

/-- For a standard unitary realization the interval results suffice for
the boundary inputs of Section 3. -/
theorem boundary_of_intervals (h : C.IsStandard)
    (intervals : ∀ d : UnitaryBlockDatum p q, d.IsValid → ∃ Q, F.IntervalResults d Q) :
    F.BoundaryInputs :=
  ⟨C.directional_pieri h.1.1 h.2.1,intervals⟩

end ClassicalFPP.UnitaryMatrixCoordinates
