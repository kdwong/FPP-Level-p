import ClassicalFPP.RationalSimpleSubcomodule

/-! Irreducibility under an isomorphic acting Lie algebra. -/

noncomputable section
open LieAlgebra LieModule
attribute [local instance] LieRing.ofAssociativeRing

/-- Pullback along a Lie algebra isomorphism preserves irreducibility. -/
theorem lieIrreducible_pullback_equiv
    {R L K M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K]
    [AddCommGroup M] [Module R M]
    [LieRingModule K M] [LieModule R K M]
    [Nontrivial M] [LieModule.IsIrreducible R K M]
    (e : L ≃ₗ⁅R⁆ K) :
    let f := (LieModule.toEnd R K M).comp e.toLieHom
    letI : LieRingModule L M := LieRingModule.compLieHom M f
    letI : LieModule R L M := LieModule.compLieHom M f
    LieModule.IsIrreducible R L M := by
  intro f
  apply LieModule.isIrreducible_compLieHom_of_eq_bot_or_eq_top f
  intro N hN
  let U : LieSubmodule R K M :=
    { N with
      lie_mem := by
        intro Y v hv
        obtain ⟨X, rfl⟩ := e.surjective Y
        change (f X) v ∈ N
        exact hN X ⟨v, hv, rfl⟩ }
  rcases IsSimpleOrder.eq_bot_or_eq_top U with hU | hU
  · left
    have h : N = U.toSubmodule := rfl
    rw [h, hU]
    rfl
  · right
    have h : N = U.toSubmodule := rfl
    rw [h, hU]
    rfl
