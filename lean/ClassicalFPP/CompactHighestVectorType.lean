import ClassicalFPP.PairIrreducibleSubquotientOfVector
import ClassicalFPP.CompactTypeFromSimple
import ClassicalFPP.RationalCompactGKModule

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (D : CompactWeightData P)

local notation "A" => ℂ ⊗[ℝ] A₀

/-- A nonzero highest vector in a finite rational compact joint module
realizes its highest weight in an actual compact type. -/
theorem exists_compactType_of_finite_rational_highestVector
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (μ : Module.Dual ℂ D.h) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ t : D.h, T.action (t : P.k) v = μ t • v)
    (hpos : ∀ t : positiveRootSubalgebra D.h D.positiveElement, T.action (t : P.k) v = 0) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ μ := by
  obtain ⟨Y, S, i, q, hY, hi, hq, w, hw, hw₀⟩ :=
    T.exists_irreducible_subquotient_preserving_vector hA v hv
  letI : FiniteDimensional ℂ S.V := FiniteDimensional.of_injective (linearMap i) hi
  letI : FiniteDimensional ℂ Y.V := FiniteDimensional.of_surjective (linearMap q) hq
  letI := Y.coaction
  have hsimple : Nontrivial Y.V ∧ ∀ S : TauCeti.Subcomodule ℂ A Y.V, S = ⊥ ∨ S = ⊤ := by
    refine ⟨hY.1, fun S ↦ hY.2 S ?_⟩
    intro x z hz
    obtain ⟨t, rfl⟩ := P.compactLiePair_full hA x
    letI := S.instComodule
    let s : S := ⟨z, hz⟩
    have he := (LinearMap.congr_fun (Y.differential t) z).trans
      (differential_natural t S.subtype s)
    rw [he]
    exact (coactComponent (tangentFunctional A t) s).property
  obtain ⟨δ, e, he⟩ := exists_compactType_equiv_of_simple Y.coaction hsimple
  letI := δ.action
  let f : Hom ℂ A (Fin δ.dim → ℂ) Y.V := ⟨e.toLinearMap, he⟩
  let qv := linearMap q w
  let z := e.symm qv
  have hz : z ≠ 0 := fun h ↦ hw₀ (e.symm.injective (h.trans e.symm.map_zero.symm))
  have hequiv_i (t : P.k) :
      linearMap i (S.action t w) = T.action t (linearMap i w) :=
    (morphism_intertwines i).1 t w
  have hequiv_q (t : P.k) : linearMap q (S.action t w) = Y.action t qv :=
    (morphism_intertwines q).1 t w
  have hdiff (t : P.k) :
      e (lieAction (B := A) _ (P.compactTangentEquiv t) z) = Y.action t qv := by
    let D' := P.compactTangentEquiv t
    have hn := differential_natural D' f z
    have hd := LinearMap.congr_fun (Y.differential D') qv
    rw [P.pairInclusion_compactTangentEquiv hA] at hd
    have hfz : f z = qv := e.apply_symm_apply qv
    rw [hfz] at hn
    exact hn.symm.trans hd.symm
  refine ⟨δ, (P.compactTypeGKModule_highest_iff hA D δ μ).mpr ⟨z, hz, ?_, ?_⟩⟩
  · intro t
    have hs : S.action (t : P.k) w = μ t • w := by
      apply hi
      rw [hequiv_i, map_smul, hw, hcart]
    have hqv : Y.action (t : P.k) qv = μ t • qv := by
      rw [← hequiv_q, hs, map_smul]
    apply e.injective
    change e (lieAction (B := A) _ (P.compactTangentEquiv (t : P.k)) z) = e (μ t • z)
    rw [hdiff, hqv, map_smul, e.apply_symm_apply]
  · intro t
    have hs : S.action (t : P.k) w = 0 := by
      apply hi
      rw [hequiv_i, map_zero, hw, hpos]
    have hqv : Y.action (t : P.k) qv = 0 := by
      rw [← hequiv_q, hs, map_zero]
    apply e.injective
    change e (lieAction (B := A) _ (P.compactTangentEquiv (t : P.k)) z) = e 0
    rw [hdiff, hqv, map_zero]

end ClassicalFPP.CartanPair
