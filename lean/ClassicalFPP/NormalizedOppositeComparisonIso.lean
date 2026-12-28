import ClassicalFPP.NormalizedRightHermitianComparison
import ClassicalFPP.RestrictedDualFiniteSupport

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (Z : Representations.{u} Q.leviPair)

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "γI" => Q.ambientPairConjugation hP
local notation "γZ" => Q.leviPairConjugation hP
local notation "Ibar" => conjugateModule (I) (γI) hB
local notation "Ih" => restrictedHermitianDual (I) (γI) hB Q.ambient_preservesBracket
local notation "Zh" => restrictedHermitianDual Z (γZ) hB Q.levi_preservesBracket
local notation "F" => Q.normalizedOppositeToCoinduced Z

include hfin in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- For irreducible Hermitian inducing data in the weakly good range, the
canonical parabolic comparison is an isomorphism if the transposed compact
local identities on the conjugate opposite induction have finite rank. -/
theorem normalizedOppositeToCoinduced_isIso_of_finiteSupport
    (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (b : Z.InvariantHermitianForm (γZ)) (hb : b.toForm.Nondegenerate)
    (hcut : ∀ s : Finset ι, FiniteDimensional ℂ
      (LinearMap.range (CompactHecke.inverseCut D hD (Ibar).coaction s))) :
    IsIso (F) := by
  obtain ⟨H, J, hJ⟩ := Q.exists_normalizedRightHermitianComparison hP hB Z b
  let Hf : I ⟶ Ih := formToRestrictedHermitianDual (I) (γI) hB Q.ambient_preservesBracket
    H.toForm H.lieInvariant H.compactInvariant
  let bf : Z ⟶ Zh := formToRestrictedHermitianDual Z (γZ) hB Q.levi_preservesBracket
    b.toForm b.lieInvariant b.compactInvariant
  let k := (Q.normalizedCoinductionFunctor).map bf
  have hbInj := formToRestrictedHermitianDual_injective Z (γZ) hB Q.levi_preservesBracket
    b.toForm b.lieInvariant b.compactInvariant hb
  let _ : Mono k := by
    constructor
    intro W f g h
    apply Q.normalizedCoinduction_hom_ext
    apply LinearMap.ext
    intro v
    apply hbInj
    have hv := congrArg (fun a : W ⟶ Q.normalizedCoinduced.{u, u, u} Zh ↦ linearMap a v) h
    have e := Q.normalizedCoinductionFunctor_counit bf
    have ef := LinearMap.congr_fun e (linearMap f v)
    have eg := LinearMap.congr_fun e (linearMap g v)
    exact ef.symm.trans ((congrArg (Q.normalizedCoinductionCounit Zh) hv).trans eg)
  have hFInj := Q.normalizedOppositeToCoinduced_injective Z hZ lam hgood hχ
  have hcomp (v : (I).V) : linearMap J.hom (linearMap Hf v) = linearMap k (linearMap (F) v) :=
    congrArg (fun a : I ⟶ Q.normalizedCoinduced.{u, u, u} Zh ↦ linearMap a v) hJ
  have hHInj : Function.Injective (linearMap Hf) := by
    intro v w hvw
    apply hFInj
    apply injective_of_mono k
    exact (hcomp v).symm.trans ((congrArg (linearMap J.hom) hvw).trans (hcomp w))
  have hsep (q : (Ibar).V)
      (hq : ∀ x : (I).V, restrictedDualEvaluation (Ibar).coaction hB (linearMap Hf x) q = 0) :
      q = 0 := by
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of (I).V).surjective q
    have hval (u : (I).V) : H.toForm v u = 0 :=
      (formToRestrictedHermitianDual_evaluation (I) (γI) hB Q.ambient_preservesBracket
        H.toForm H.lieInvariant H.compactInvariant v u).symm.trans (hq u)
    have hv : linearMap Hf v = 0 := by
      apply restrictedHermitianEvaluation_injective (I) (γI) hB Q.ambient_preservesBracket
      apply LinearMap.ext
      intro u
      have hu := H.hermitian.eq_iff.mp (hval u)
      simpa only [map_zero, LinearMap.zero_apply, Hf, formToRestrictedHermitianDual_evaluation] using hu
    have hv₀ := hHInj (hv.trans ((linearMap Hf).map_zero).symm)
    rw [hv₀, map_zero]
  have hHSurj := PairHecke.surjective_restrictedDual_of_separating_finiteSupport
    D hD hfin Q.ambient_preservesBracket hB Hf hsep hcut
  have hFSurj : Function.Surjective (linearMap (F)) := by
    intro y
    obtain ⟨x, hx⟩ := hHSurj (linearMap J.inv (linearMap k y))
    refine ⟨x, injective_of_mono k ?_⟩
    have he := LinearMap.congr_fun (congrArg linearMap J.inv_hom_id) (linearMap k y)
    exact (hcomp x).symm.trans ((congrArg (linearMap J.hom) hx).trans he)
  let E := isoOfBijective (F) ⟨hFInj, hFSurj⟩
  change IsIso E.hom
  infer_instance

end ClassicalFPP.ProperThetaStableParabolic
