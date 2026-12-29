import SharedGK.Modules.Basic
import ClassicalFPP.RelativePBWLeft
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V S : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [Semiring S] [Algebra ℂ S]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The PBW equivalence identifies induction from a complementary
subalgebra with the enveloping algebra of its complement tensored
with the inducing space. -/
theorem exists_compactLieInduced_tensorEquiv_of_complement
    (H N : LieSubalgebra ℂ g) (h : IsCompl N.toSubmodule H.toSubmodule)
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ E : U N ⊗[ℂ] V ≃ₗ[ℂ] compactLieInducedModule H d, ∀ a v,
      E (a ⊗ₜ[ℂ] v) = Umap N.incl a • compactLieInducedGenerator H d v := by
  classical
  let M := compactLieInducedModule H d
  let j := compactLieInducedGenerator H d
  let inc := Umap N.incl
  let I := Module.Free.ChooseBasisIndex ℂ N
  let J := Module.Free.ChooseBasisIndex ℂ H
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let b := Module.Free.chooseBasis ℂ N
  let bN := b.map (LinearEquiv.refl ℂ N : N ≃ₗ[ℂ] N.toSubmodule)
  obtain ⟨L, hL, _⟩ :=
    exists_compactLieInduced_PBW_equiv H d N.toSubmodule h bN (Module.Free.chooseBasis ℂ H)
  let K := TensorProduct.equivFinsuppOfBasisLeft (N := V) b.pbwBasis
  let E : U N ⊗[ℂ] V ≃ₗ[ℂ] M := K.trans L.symm
  have he (a : U N) (v : V) : E (a ⊗ₜ[ℂ] v) = inc a • j v := by
    let F := E.toLinearMap.comp ((TensorProduct.mk ℂ (U N) V).flip v)
    let G := (LinearMap.applyₗ (R := ℂ) (j v)).comp
      ((Algebra.lsmul ℂ ℂ M).toLinearMap.comp inc.toLinearMap)
    have hFG : F = G := by
      apply b.pbwBasis.ext
      intro α
      change L.symm (K (b.pbwBasis α ⊗ₜ[ℂ] v)) = inc (b.pbwBasis α) • j v
      apply L.injective
      rw [LinearEquiv.apply_symm_apply]
      have hK : K (b.pbwBasis α ⊗ₜ[ℂ] v) = Finsupp.single α v := by
        simp [K, Finsupp.mapRange_single]
      rw [hK, Module.Basis.pbwBasis_apply, map_pbwMonomial]
      exact (hL α v).symm
    exact LinearMap.congr_fun hFG a
  exact ⟨E, he⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For complementary Lie subalgebras, induction from one restricts to a
free module over the enveloping algebra of the other. More generally, the
restriction is free over any algebra over which the complementary enveloping
algebra is free by left multiplication. -/
theorem compactLieInduced_free_of_complement
    (H N : LieSubalgebra ℂ g) (h : IsCompl N.toSubmodule H.toSubmodule)
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ V) (φ : S →ₐ[ℂ] U N)
    (hfree : letI := Module.compHom (U N) φ.toRingHom; Module.Free S (U N)) :
    letI := Module.compHom (compactLieInducedModule H d) ((Umap N.incl).comp φ).toRingHom
    Module.Free S (compactLieInducedModule H d) := by
  classical
  let M := compactLieInducedModule H d
  let j := compactLieInducedGenerator H d
  let inc := Umap N.incl
  let _ : Module S M := Module.compHom M (inc.comp φ).toRingHom
  let _ : Module S (U N) := Module.compHom (U N) φ.toRingHom
  let _ : Module.Free S (U N) := hfree
  let _ : IsScalarTower ℂ S (U N) :=
    ⟨fun c r a ↦ by
      change φ (c • r) * a = c • (φ r * a)
      rw [map_smul, smul_mul_assoc]⟩
  obtain ⟨E, he⟩ := exists_compactLieInduced_tensorEquiv_of_complement H N h d
  let E' : U N ⊗[ℂ] V ≃ₗ[S] M :=
    { toEquiv := E.toEquiv
      map_add' := E.map_add
      map_smul' := by
        intro r z
        change E (r • z) = inc (φ r) • E z
        induction z using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul a v =>
          rw [TensorProduct.smul_tmul', he, he]
          change inc (φ r * a) • j v = inc (φ r) • (inc a • j v)
          rw [map_mul, mul_smul]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  exact Module.Free.of_equiv E'

end ClassicalFPP
