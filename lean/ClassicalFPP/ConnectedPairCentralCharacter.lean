import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.DixmierCentralScalars
import ClassicalFPP.FiniteSimpleCentralCharacter
import ClassicalFPP.BottomLayerResidualShift
import Mathlib.LinearAlgebra.FreeAlgebra

noncomputable section

open Cardinal ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] {P : GKCoordinates B g} [P.Presentation] (T : Representations.{u} P)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

/-- An irreducible module for a connected pair has an infinitesimal
character whenever both Lie algebras of the pair are finite-dimensional. -/
theorem exists_centralCharacter_of_connected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hT : T.IsIrreducible) :
    ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
      ∀ z v, (UniversalEnvelopingAlgebra.lift ℂ T.action) z.val v = χ z • v := by
  let _ : LieRingModule g T.V := LieRingModule.compLieHom _ T.action
  let _ : LieModule ℂ g T.V := LieModule.compLieHom _ T.action
  let _ : Module U T.V := T.envelopingModule
  let _ : IsScalarTower ℂ U T.V := IsScalarTower.of_algebraMap_smul (by
    intro c v
    change (UniversalEnvelopingAlgebra.lift ℂ T.action) (algebraMap ℂ U c) v = c • v
    rw [(UniversalEnvelopingAlgebra.lift ℂ T.action).commutes]
    rfl)
  let _ : SMulCommClass U ℂ T.V := ⟨fun z c v ↦
    ((UniversalEnvelopingAlgebra.lift ℂ T.action) z).map_smul c v⟩
  have hι (x : g) (v : T.V) : UniversalEnvelopingAlgebra.ι ℂ x • v = ⁅x, v⁆ := by
    change (UniversalEnvelopingAlgebra.lift ℂ T.action) (UniversalEnvelopingAlgebra.ι ℂ x) v =
      T.action x v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  let _ : IsSimpleModule U T.V :=
    (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule hι).mp
      (T.lieIrreducible_of_connected hB hconn hT)
  let _ : Nontrivial T.V := hT.1
  have hU : Module.rank ℂ U ≤ ℵ₀ := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := U)
    have h := Algebra.rank_adjoin_le (R := ℂ) (s : Set U)
    rw [hs, (Subalgebra.topEquiv (R := ℂ) (A := U)).toLinearEquiv.rank_eq] at h
    exact h.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
  let p := (LinearMap.toSpanSingleton U T.V v).restrictScalars ℂ
  have hp : Function.Surjective p := IsSimpleModule.toSpanSingleton_surjective U hv
  have hV : Module.rank ℂ T.V ≤ ℵ₀ := (LinearMap.rank_le_of_surjective p hp).trans hU
  apply exists_centralCharacter_of_scalarAction
  intro z
  let f : Module.End U T.V :=
    { toFun := fun v ↦ z.val • v
      map_add' := fun v w ↦ smul_add z.val v w
      map_smul' := by
        intro a v
        change z.val • (a • v) = a • (z.val • v)
        rw [← mul_smul, ← mul_smul, (Subalgebra.mem_center_iff.mp z.property a).symm] }
  have hf : f ∈ Subalgebra.center ℂ (Module.End U T.V) := by
    apply Subalgebra.mem_center_iff.mpr
    intro G
    apply LinearMap.ext
    intro w
    exact G.map_smul z.val w
  exact centralEnd_scalar_of_countableRank hV ⟨f, hf⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.BottomLayerCartan

open Langlands.RealCoveringGroups
open scoped TensorProduct

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

include C in
/-- An irreducible module for the compact-connected Levi pair has an
infinitesimal character. -/
theorem exists_infinitesimalCharacter_of_leviIrreducible
    (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible) :
    ∃ χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter L.action χ := by
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.of_injective
      (Q.compactLieAtLeviGroup C.ambientPoints).inclusion.toLinearMap C.compactInclusion_injective
  exact L.exists_centralCharacter_of_connected C.leviPoints C.leviConnected hL

end ClassicalFPP.BottomLayerCartan
