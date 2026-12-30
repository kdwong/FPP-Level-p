import AlgebraicFPP.MatrixFactorCartan
import AlgebraicFPP.Symplectic.MatrixPolarSymmetry

/-! A compact character on one matrix ideal forces reflection symmetry of its parameter. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.MatrixFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] {n : ℕ}
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : Fin n → D.h)
  (ha : ∀ i, LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (a i)) =
    e (single i i 1,0))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "g₂" => (LieHom.snd ℂ (M) S).comp e.symm.toLieHom
local notation "k" => (j).toLinearMap.comp C.includeCompact

variable [IsLieAbelian Q.C.h]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  [Nonempty (Fin n)]

include ha in
theorem symmetric (s : Fin n → Bool)
    (hs : ∀ Y : Q.l, Y.val ∈ P.k → ∀ i l, (f) Y i l ≠ 0 → s i = s l)
    (hk : ∀ i l, i ≠ l → s i = s l → (e (single i l 1,0)).val ∈ P.k)
    (X : Representations.{0} Q.leviPair) (τ : LeviCompactType B) (ζ : Dual ℂ D.h)
    (ho : τ.Occurs X.coaction) (hζ : C.IsLeviHighestWeight τ ζ)
    (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
    (hc : ∀ i l, s i = s l → ζ (a i) = ζ (a l))
    (m : ℂ) (R : Frame s) (b : Bool) (hb : b = true → ∀ i, R.mate i ≠ i)
    (hw : ∀ i, ζ (a i) + ζ (a (R.permutation b i)) = 2*m) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, lam (C.includeCompact (a (σ i))) =
      2*m - lam (C.includeCompact (a i)) := by
  let w := fun i ↦ ζ (a i)
  let F := (weightedTrace w).comp (f).toLinearMap
  have hF (Y Z : Q.l) (hY : Y.val ∈ P.k) : F ⁅Y,Z⁆ = 0 := by
    change weightedTrace w ((f) ⁅Y,Z⁆) = 0
    rw [(f).map_lie]
    exact weightedTrace_bracket w _ _ (fun i l h ↦ hc i l (hs Y hY i l h))
  obtain ⟨v,p,hn,hd,hf⟩ := C.compact_ideal_coefficient X τ ζ ho hζ (g₂) F hF
    (trace_cartan C e a ha ζ)
  have h₂ (Y : M) : (g₂) (e (Y,0)) = 0 := congrArg Prod.snd (e.symm_apply_apply _)
  have hdi (i : Fin n) : ScalarOn X.action v p (e (single i i 1,0)) (w i) := by
    have h := hd (a i) (by rw [ha,h₂])
    rwa [ha] at h
  have hof (i l : Fin n) (hil : i ≠ l) (h : s i = s l) :
      ScalarOn X.action v p (e (single i l 1,0)) 0 := by
    apply hf _ (h₂ _) (hk i l hil h)
    change weightedTrace w (e.symm (e (single i l 1,0))).1 = 0
    rw [e.symm_apply_apply,weightedTrace_single,if_neg hil]
  let r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n :=
    { toFun := fun H ↦ ⟨(f) ((j) H),diagonal C e a ha H⟩
      map_add' := fun _ _ ↦ Subtype.ext (((f).comp (j)).map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (((f).comp (j)).map_smul _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (((f).comp (j)).map_lie _ _) }
  have hr : (matrixDiagonalLie n).incl.comp r = (f).comp (j) := by
    apply LieHom.ext
    intro H
    rfl
  have hparam (i : Fin n) : productMatrixParameterRow Q n e r hr lam i =
      lam (C.includeCompact (a i)) := by
    rw [productMatrixParameterRow]
    apply congrArg lam
    apply Subtype.ext
    change (e ((matrixDiagonalUnit n i).val,0)).val = ((j) (C.includeCompact (a i))).val
    rw [matrixDiagonalUnit_coe,ha]
  obtain ⟨σ,hσ⟩ := R.symmetric_parameter Q n e r hr b X lam hχ v p hn w m hw hdi hb hof
  exact ⟨σ,fun i ↦ by simpa only [hparam] using hσ i⟩

end ClassicalFPP.PolarRestriction.MatrixFactor
