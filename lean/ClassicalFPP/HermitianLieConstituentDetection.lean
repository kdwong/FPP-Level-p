import ClassicalFPP.HermitianEigenvectorLift
import ClassicalFPP.LieSurjectiveSection

/-! Detection on an actual irreducible submodule of a Hermitian Lie module. -/

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 150000

namespace ClassicalFPP

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [LieRingModule g V] [LieModule ℂ g V]
  [AddCommGroup W] [Module ℂ W]

/-- If adjoints of Lie operators are again Lie operators, every actual
invariant subspace has an invariant complement. -/
theorem hermitianLieSubmodule_exists_isCompl
    (J : g → g)
    (hadj : ∀ X : g, ∀ u v : V, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (S : LieSubmodule ℂ g V) :
    ∃ T : LieSubmodule ℂ g V, IsCompl S T := by
  exact TauCeti.exists_isCompl_of_equivariant_projection
    (ψ := S.toSubmodule.starProjection.toLinearMap)
    (fun v ↦ S.toSubmodule.starProjection_apply_mem v)
    (fun v hv ↦ Submodule.starProjection_eq_self_iff.mpr hv)
    (fun X v ↦ lieSubmodule_starProjection_lie J hadj S X v)

/-- A linear map nonzero on a prescribed invariant subspace is nonzero
on an actual irreducible Lie submodule contained in that subspace.
Only the source carries a Hermitian structure; the linear map need not
intertwine a Lie action on its target. -/
theorem exists_irreducible_lieSubmodule_detected_of_adjoint
    (J : g → g)
    (hadj : ∀ X : g, ∀ u v : V, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (K : LieSubmodule ℂ g V) (F : V →ₗ[ℂ] W)
    (hF : F.comp K.incl.toLinearMap ≠ 0) :
    ∃ T : LieSubmodule ℂ g V, T ≤ K ∧ LieModule.IsIrreducible ℂ g T ∧
      F.comp T.incl.toLinearMap ≠ 0 := by
  classical
  letI : ComplementedLattice (LieSubmodule ℂ g V) :=
    ⟨hermitianLieSubmodule_exists_isCompl J hadj⟩
  by_contra hn
  have hzero (T : LieSubmodule ℂ g V) (hT : IsAtom T) (hTK : T ≤ K) :
      F.comp T.incl.toLinearMap = 0 := by
    by_contra hne
    exact hn ⟨T, hTK, (TauCeti.isIrreducible_iff_isAtom T).mpr hT, hne⟩
  have hker : K.toSubmodule ≤ F.ker := by
    rw [← sSup_atoms_le_eq K, LieSubmodule.sSup_toSubmodule_eq_iSup]
    refine iSup_le fun T ↦ iSup_le fun hT ↦ ?_
    intro v hv
    exact LinearMap.congr_fun (hzero T hT.1 hT.2) ⟨v, hv⟩
  apply hF
  apply LinearMap.ext
  intro v
  exact hker v.property

end ClassicalFPP
