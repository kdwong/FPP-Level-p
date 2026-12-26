import ClassicalFPP.ProjectedStabilizerFiniteReduction
import ClassicalFPP.BlockTangentComplement
import ClassicalFPP.AffineSubgroupProductConnected

noncomputable section

open Langlands.AlgebraicGeometry TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP

open RationalComodule

universe u

/-- The centralizer of a semisimple tangent in a connected complex
affine algebraic group of finite type is connected. -/
theorem finiteSemisimpleCentralizerConnected : FiniteSemisimpleCentralizerConnected.{u} := by
  intro A V _ _ _ _ _ _ hA d D J
  intro hd hD hJ
  classical
  letI := d
  obtain ⟨N, n, b, w, hb, hw⟩ := exists_faithful_eigenbasis D hd hD
  letI := N.instComodule
  have hb' := lieAction_injective_of_surjective_coordinate b hb
  have hJ' (p : A →ₐ[ℂ] ℂ) : J.toIdeal ≤ RingHom.ker p.toRingHom ↔
      Commute (atPoint p N.instComodule) (lieAction N D) := by
    rw [hJ p, commute_atPoint_lieAction_iff d (toConv p) D hd,
      commute_atPoint_lieAction_iff N.instComodule (toConv p) D hb']
  have hD' : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤ :=
    regular_eigenspaces_span_of_detecting_representation D hd hD
  obtain ⟨z, hz⟩ := exists_separating_realPart w
  let l (i : Fin n) := (z * w i).re
  let I := blockUnitriangularHopfIdeal (B := A) b (OrderDual.toDual ∘ l)
  let K := blockTriangularHopfIdeal (B := A) b l
  let B := A ⧸ I.toIdeal
  let C := A ⧸ K.toIdeal
  let r : A →ₐc[ℂ] B := Bialgebra.Quotient.mkBialgHom I.toIdeal
  let s : A →ₐc[ℂ] C := Bialgebra.Quotient.mkBialgHom K.toIdeal
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
  have hs : Function.Surjective s := Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective r.toAlgHom hr
  letI : Algebra.FiniteType ℂ C := Algebra.FiniteType.of_surjective s.toAlgHom hs
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  letI : FiniteDimensional ℂ (hopfAugmentationIdeal ℂ A).Cotangent :=
    finiteDimensional_cotangent_of_noetherian
  letI : IsReduced A := isReduced_hopf_overComplex
  letI : IsDomain A := isDomain_of_connected_reduced_hopf (K := ℂ) hA
  have hmul := subgroupProductCoordinate_injective_of_tangent_isCompl hA r s hr hs
    (blockSubgroups_tangent_isCompl b hb D w hw z)
  have htriv (F : Type u) [Field F] [Algebra ℂ F] (p : B →ₐ[ℂ] F) (q : C →ₐ[ℂ] F)
      (h : p.comp r.toAlgHom = q.comp s.toAlgHom) :
      p.comp r.toAlgHom = (Algebra.ofId ℂ F).comp (Bialgebra.counitAlgHom ℂ A) := by
    let l' : Fin n → ULift.{u} ℝ := fun i ↦ ⟨l i⟩
    refine blockSubgroups_intersection_is_identity l' b hb (p.comp r.toAlgHom) ?_ ?_
    · rw [h]
      intro x hx
      change q (s x) = 0
      rw [show s x = 0 from Ideal.Quotient.eq_zero_iff_mem (I := K.toIdeal) |>.mpr hx, map_zero]
    · intro x hx
      change p (r x) = 0
      rw [show r x = 0 from Ideal.Quotient.eq_zero_iff_mem (I := I.toIdeal) |>.mpr hx, map_zero]
  have hC := idempotent_trivial_of_dominant_subgroup_product r s hr hs hmul htriv
  obtain ⟨p, q, _, hpq, _⟩ :=
    exists_blockTriangularSpecialization_section b D hD' w hw hb z hz J hJ'
  intro x hx
  have hqx : q x * q x = q x := by rw [← map_mul, hx]
  rcases hC (q x) hqx with h | h
  · apply Or.inl
    have e := congrArg p h
    change (p.comp q) x = p 0 at e
    rw [hpq, AlgHom.id_apply, map_zero] at e
    exact e
  · apply Or.inr
    have e := congrArg p h
    change (p.comp q) x = p 1 at e
    rw [hpq, AlgHom.id_apply, map_one] at e
    exact e

namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The compact stabilizer of an actual projected parameter is connected. -/
theorem projectedParameterCompactStabilizer_connected (a : C.Weight) :
    ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1 :=
  C.projectedParameterCompactStabilizer_connected_of_finiteCentralizers
    finiteSemisimpleCentralizerConnected a

end BottomLayerCartan

end ClassicalFPP
