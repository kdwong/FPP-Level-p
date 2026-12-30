import AlgebraicFPP.Symplectic.FibreParameterRestriction
import AlgebraicFPP.Symplectic.FibreTransport
import AlgebraicFPP.UnitaryLeviCharacter

/-! Restriction to a labelled unitary Levi in compatible Cartan coordinates. -/
noncomputable section
open CategoryTheory LieModule LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)


variable {A₀ B₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P₀ : CartanPair A₀ g₀} (T : ProperThetaStableParabolic P₀ B₀)
  [P₀.pairCoordinates.Presentation] [T.ambientPair.Presentation]

theorem block_character_of_cartan (r : Q.levi ≃ₗ⁅ℂ⁆ T.l)
    (b : Module.Basis (Fin p ⊕ Fin q) ℂ T.C.h)
    (hb : ∀ i, C.lie (r.symm (LieSubalgebra.inclusion T.cartan_le_levi (b i))).val =
      single (finSumFinEquiv i) (finSumFinEquiv i) 1)
    (Z : Representations.{0} T.leviPair) (η : Module.Dual ℂ T.C.h)
    (hz : T.HasLeviInfinitesimalCharacter Z η) (u : ℝ)
    (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
    (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)
    (he : ∀ i, η (b (σ i)) = (d.leviContent i.1 : ℂ) +
      (d.splitExponent i : ℂ) - (u : ℂ)) :
    Q.HasBlockCharacter u (Z.action.comp r.toLieHom) := by
  let E := Q.blockRealization.pull r.symm
  let a := b.reindex finSumFinEquiv
  have ha (i : Fin (p+q)) :
      E.matrix (LieSubalgebra.inclusion T.cartan_le_levi (a i)) = single i i 1 := by
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rw [show a (finSumFinEquiv j) = b j by
      simp only [a,Module.Basis.reindex_apply,Equiv.symm_apply_apply]]
    exact hb j
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let n := (d.block k).topSize + (d.block k).bottomSize
  let e := blockAxes σ k hs
  have h := E.parameter_restriction (Q := T) e a ha Z η hz
  have hi : Z.action.comp (E.inclusion e) =
      (Z.action.comp r.toLieHom).comp (Q.blockInclusion σ k hs) := by
    apply LieHom.ext
    intro M
    change Z.action (E.inclusion e M) = Z.action (r (Q.blockInclusion σ k hs M))
    apply congrArg Z.action
    apply r.symm.injective
    exact (Q.blockRealization.pull_inclusion e r.symm M).trans
      (r.symm_apply_apply (Q.blockRealization.inclusion e M)).symm
  have hv : (fun i : Fin n ↦ a.dualBasis.repr η (e i).val) =
      fun i ↦ (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ) := by
    funext i
    rw [Module.Basis.dualBasis_repr]
    change η (a (finSumFinEquiv (σ ⟨k,i⟩))) = _
    rw [show a (finSumFinEquiv (σ ⟨k,i⟩)) = b (σ ⟨k,i⟩) by
      simp only [a,Module.Basis.reindex_apply,Equiv.symm_apply_apply]]
    exact he ⟨k,i⟩
  rw [hi,hv] at h
  exact h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
