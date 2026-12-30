import AlgebraicFPP.LeftOppositePieces
import AlgebraicFPP.LeftDualTensor
import ClassicalFPP.ParabolicCentralWordSeparation
import ClassicalFPP.OppositeInducedInfinitesimalCharacter

/-! A central polynomial separating a primitive class from all its
positive-degree evaluations in normalized coinduction. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

open ClassicalFPP.ABPTV

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ M)

set_option maxHeartbeats 1200000 in
/-- Write ν for the inducing infinitesimal character shifted by ρ(u).
On the bounded nonconstant evaluations the Levi projection of a suitable
central element satisfies a polynomial which does not vanish at its
ambient scalar of parameter ν. -/
theorem exists_evaluation_annihilator
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation
      ((lam + (2 : ℂ) • Q.rhoU) + Q.rhoL)).comp p))
    (n : ℕ) (F : M →ₗ[ℂ] Q.oppositeProducts n →ₗ[ℂ] V)
    (hF : ∀ x m y, F (ρ x m) y = σ x (F m y) - F m (Q.oppositeProductsAction n x y)) :
    ∃ (z : Z (U 𝔤)) (a : Polynomial ℂ),
      a.eval (Q.C.centralCharacter (lam + Q.rhoU) z) ≠ 0 ∧
      ∀ m, F ((Polynomial.aeval (lift ρ (ParabolicPBW.centralProjection Q z).val) a) m) = 0 := by
  classical
  obtain ⟨I, E, words, hE⟩ := Q.exists_oppositeProducts_weight_basis n
  let : Finite I := Module.Finite.finite_basis E
  let _ := Fintype.ofFinite I
  let μ (i : I) := Q.radicalWordWeight (words i)
  let ν := lam + Q.rhoU
  let ω := ν + Q.rhoU
  obtain ⟨z, hz₀⟩ := Q.exists_centralElement_distinguishes_radicalWordWeights
    lam hgood 0 le_rfl words (fun i ↦ (hE i).1)
  have hz (i : I) : Q.C.centralCharacter ν z ≠ Q.C.centralCharacter (ν + μ i) z := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hz₀ i
  let zL := ParabolicPBW.centralProjection Q z
  let evalLevi (v : Module.Dual ℂ Q.C.h) :=
    cartanEnvelopingEvaluation ((ω + v) + Q.rhoL) (p zL)
  let polynomial : Polynomial ℂ := ∏ i : I, (Polynomial.X - Polynomial.C (evalLevi (μ i)))
  have hχ' : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation (ω + Q.rhoL)).comp p) := by
    have hω : lam + (2 : ℂ) • Q.rhoU = ω := by
      dsimp only [ω, ν]
      rw [two_smul, add_assoc]
    rw [← hω]
    exact hχ
  have hshift (v : Module.Dual ℂ Q.C.h) :
      evalLevi v = Q.C.centralCharacter (ν + v) z := by
    have hc := DFunLike.congr_fun (Q.leviCartanProjection_comp_centralProjection p hp) z
    change p zL = Q.C.oppositeProjection z at hc
    change cartanEnvelopingEvaluation ((ω + v) + Q.rhoL) (p zL) =
      cartanEnvelopingEvaluation ((ν + v) + Q.C.rho) (Q.C.oppositeProjection z)
    rw [hc, Q.shiftedCartan_eq (ν + v)]
    congr 1
    dsimp only [ω]
    abel_nf
  refine ⟨z, polynomial, ?_, ?_⟩
  · change (Polynomial.evalRingHom (Q.C.centralCharacter ν z))
      (∏ i : I, (Polynomial.X - Polynomial.C (evalLevi (μ i)))) ≠ 0
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change (Polynomial.X - Polynomial.C (evalLevi (μ i))).eval (Q.C.centralCharacter ν z) ≠ 0
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hshift]
      using sub_ne_zero.mpr (hz i)
  · let d := Q.oppositeProductsAction n
    let d' := contragredientLie d
    have basis (i : I) (H : Q.C.h) : d' (j H) (E.dualBasis i) = μ i H • E.dualBasis i :=
      contragredientLie_basis d E (j H) (fun k ↦ μ k H) (fun k ↦ (hE k).2.2 H) i
    obtain ⟨T, hT, inter⟩ := dualTensorEvaluation d σ ρ F hF
    let A := lift ρ zL.val
    let L := lift (diagonalTensorLieAction d' σ) zL.val
    have hpoly : Polynomial.aeval L polynomial = 0 :=
      Q.tensor_shiftProduct_aeval_eq_zero_of_leviInfinitesimalCharacter
        d' σ E.dualBasis μ basis ω p hp hχ' zL
    intro m
    apply hT
    have h := endomorphism_aeval_intertwines T A L (inter zL.val) polynomial m
    rw [hpoly, LinearMap.zero_apply] at h
    exact h

end ClassicalFPP.ProperThetaStableParabolic
