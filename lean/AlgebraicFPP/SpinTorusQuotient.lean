import AlgebraicFPP.BialgebraFactorization
import AlgebraicFPP.SpinTorusSquare
import AlgebraicFPP.CompactTorusLattice
import AlgebraicFPP.Inflation

/-! The torus of the orthogonal quotient is obtained by division
of each Laurent exponent by two. -/

noncomputable section
open Module LieAlgebra Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 2500
set_option quotPrecheck false

namespace ClassicalFPP.ABPTV.Inflation

variable {A B g I : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (p : Inflation A B)
  {D : CompactWeightData P} {e : Basis I ℂ D.h}

theorem tangent_to_quotient (Y : P.k) :
    coordinateTangentMap p.pullℂ ((p.upstairs P).compactTangentEquiv Y) =
      P.compactTangentEquiv Y := by
  have he (T) : coordinateTangentMap p.pullℂ T = p.tangent T := by
    apply tangentFunctional_injective
    rw [coordinateTangentMap_functional]
    exact p.differential T
  rw [he]
  apply P.injective_inclusion
  exact ((p.upstairs P).compactTangentEquiv_inclusion Y).trans
    (P.compactTangentEquiv_inclusion Y).symm

/-- Restriction to the compact torus on the quotient. -/
theorem quotient_torus (R : SpinTorus (p.weights D) e)
    (hz : toConv (R.z.comp p.pullℂ.toAlgHom) = 1) :
    ∃ T : CompactTorusMap D e 1, (torusSquare I).comp T.restrict = R.restrict.comp p.pullℂ := by
  let φ := R.restrict.comp p.pullℂ
  have hk (i : I) :
      (halfTurn i).comp φ.toAlgHom = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) := by
    change ((halfTurn i).comp R.restrict.toAlgHom).comp p.pullℂ.toAlgHom = _
    rw [R.full_rotation]
    exact congrArg WithConv.ofConv hz
  obtain ⟨f,hf⟩ := bialgebra_factorization φ (torusSquare I) (torusSquare_injective I)
    (range_torusSquare φ hk)
  refine ⟨⟨f, fun i ↦ ?_⟩, hf⟩
  have h := congrArg (fun q ↦ coordinateTangentMap q (diagonalLaurentTangent i)) hf
  dsimp only [φ] at h
  rw [coordinateTangentMap_comp, LieHom.comp_apply, torusSquare_tangent, map_smul,
    coordinateTangentMap_comp, LieHom.comp_apply, R.tangent, map_smul] at h
  rw [one_smul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    (h.trans (congrArg ((2 : ℂ) • ·) (tangent_to_quotient (P := P) p (e i))))

end ClassicalFPP.ABPTV.Inflation
