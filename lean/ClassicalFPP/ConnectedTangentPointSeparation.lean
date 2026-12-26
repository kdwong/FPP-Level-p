import ClassicalFPP.SemisimpleTangentCharacters
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.HopfCotangentInjection
import ClassicalFPP.AugmentationCotangent
noncomputable section
open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
namespace ClassicalFPP.RationalComodule
universe u
variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
local notation "L" => AlgebraicGroupLieAlgebra ℂ B
/-- Connectedness and spanning by diagonalizable invariant tangents
imply separation by complex points, without a finite-type hypothesis. -/
theorem algebraicPointsSeparate_of_connected_of_semisimpleTangents
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hspan : Submodule.span ℂ { D : L |
      (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤ } = ⊤) :
    AlgebraicPointsSeparate B := by
  letI : IsReduced B := isReduced_hopf_overComplex
  letI : IsDomain B := isDomain_of_connected_reduced_hopf (K := ℂ) hconn
  let I : Ideal B := ⨅ p : B →ₐ[ℂ] ℂ, RingHom.ker p.toRingHom
  have hmem (x : B) : x ∈ I ↔ ∀ p : B →ₐ[ℂ] ℂ, p x = 0 := by
    change x ∈ (⨅ p : B →ₐ[ℂ] ℂ, RingHom.ker p.toRingHom) ↔ _
    refine Ideal.mem_iInf.trans (forall_congr' fun p ↦ ?_)
    exact RingHom.mem_ker (f := p.toRingHom)
  have hstable (x : B) (hx : x ∈ I) (D : L) : D.val x ∈ I := by
    apply (hmem _).mpr
    intro p
    let f : L →ₗ[ℂ] ℂ :=
      { toFun := fun d ↦ p (d.val x)
        map_add' := fun d e ↦ by change p (d.val x + e.val x) = _; rw [map_add]
        map_smul' := fun c d ↦
          show p (c • d.val x) = c • p (d.val x) from p.toLinearMap.map_smul c _ }
    have hf : Submodule.span ℂ { d : L |
        (⨆ a : ℂ, Module.End.eigenspace d.val.toLinearMap a) = ⊤ } ≤ f.ker := by
      apply Submodule.span_le.mpr
      intro d hd
      exact LinearMap.mem_ker.mpr
        (derivation_eval_eq_zero_of_semisimple_of_forall_eval_eq_zero d hd x
          ((hmem x).mp hx) p)
    exact LinearMap.mem_ker.mp (hf (hspan.symm ▸ Submodule.mem_top (x := D)))
  intro x y hxy
  let z := x - y
  have hz : z ∈ I := (hmem z).mpr (fun p ↦ by rw [map_sub, hxy p, sub_self])
  obtain ⟨C, hC, hzC⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := ℂ) z
  letI : Module.Finite ℂ C.toSubmodule := hC
  let N := C.toRegularSubcomodule
  letI : Module.Finite ℂ N := C.toRegularSubcomodule_finite
  let b := Module.finBasis ℂ N
  let H := coefficientHopfAlgebra (B := B) b
  let f := coefficientHopfInclusion (B := B) b
  letI : IsDomain H := coefficientHopfAlgebra_isDomain b hconn
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing ℂ H
  have hs : Function.Surjective (hopfTangentRestriction f) :=
    hopfTangentRestriction_surjective f (coefficientHopfInclusion_injective b)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ H) :=
    Module.Finite.of_surjective (hopfTangentRestriction f) hs
  letI : FiniteDimensional ℂ (hopfAugmentationIdeal ℂ H).Cotangent :=
    finiteDimensional_augmentationCotangent
  let J : Ideal H := Ideal.comap f.toAlgHom.toRingHom I
  have hJ : J ≤ hopfAugmentationIdeal ℂ H := by
    intro a ha
    change Coalgebra.counit (R := ℂ) a = 0
    exact (CoalgHomClass.counit_comp_apply f a).symm.trans
      ((hmem (f a)).mp ha (Bialgebra.counitAlgHom ℂ B))
  have hJs (d : AlgebraicGroupLieAlgebra ℂ H) (a : H) (ha : a ∈ J) : d.val a ∈ J := by
    obtain ⟨d', rfl⟩ := hs d
    change f ((hopfTangentRestriction f d').val a) ∈ I
    rw [hopfTangentRestriction_derivation]
    exact hstable (f a) ha d'
  have hzero := invariantDerivationStableIdeal_eq_bot_of_noetherian_domain J hJ hJs
  have hc := matrixCoefficient_mem_range_coefficientHopfInclusion (B := B) b
    ((Coalgebra.counit (R := ℂ) (A := B)).comp (SMulMemClass.subtype N)) (⟨z, hzC⟩ : N)
  rw [TauCeti.Comodule.matrixCoefficient_counit_comp_subtype N] at hc
  obtain ⟨a, ha⟩ := hc
  change f a = z at ha
  have haJ : a ∈ J := show f a ∈ I from ha.symm ▸ hz
  have ha0 : a = 0 := by simpa only [hzero, Ideal.mem_bot] using haJ
  exact sub_eq_zero.mp (ha.symm.trans (ha0 ▸ map_zero f))
end ClassicalFPP.RationalComodule
