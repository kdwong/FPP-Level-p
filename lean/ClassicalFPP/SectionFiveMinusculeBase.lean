import ClassicalFPP.SectionFiveMinusculeWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedRootEquiv
import LanglandsLean.AlgebraicGroups.RootData.CartanTypeIntegralPairingTransport

/-! The standard simple roots of the actual complex symplectic Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
  isKilling_sp isKilling_complexification isCartanSubalgebra_symplecticDiagonalCartan
  isTriangularizable_symplecticDiagonalCartan isCartanSubalgebra_complexifiedLieSubalgebra

variable {r : ℕ}
local notation "𝔞" => symplecticDiagonalCartan (ι := Fin r)
local notation "𝔥" => minusculeCartan (I := Fin r)

theorem exists_minusculeRootEquiv :
    ∃ e : (𝔞).root ≃ (𝔥).root,
      (∀ (α : (𝔞).root) (X : 𝔞) (Z : 𝔥),
        Z.val = SectionFour.symplecticRealInclusion X.val → (e α).1 Z = (α.1 X : ℂ)) ∧
      ∀ α : (𝔞).root, ((IsKilling.coroot (e α).1 : 𝔥) : LieAlgebra.Symplectic.sp (Fin r) ℂ) =
        SectionFour.symplecticRealInclusion ((IsKilling.coroot α.1 : 𝔞) : _) := by
  let aC := complexifiedLieSubalgebra 𝔞
  let c := SectionFour.symplecticComplexification (I := Fin r)
  let d := c.ofSubalgebras aC 𝔥 rfl
  obtain ⟨e, hv, hc⟩ := exists_rootEquiv_complexifiedSplitCartan 𝔞
  obtain ⟨E, hcor, hspace, _⟩ :=
    Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv aC 𝔥 c rfl
  have hvalue (α : aC.root) (H : aC) : (E.indexEquiv α).1 (d H) = α.1 H := by
    obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
    have hY := (hspace α X).mpr hX
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hY (d H)
    have he : ⁅c H.val, c X⁆ = α.1 H • c X := calc
      _ = c ⁅H.val, X⁆ := (c.map_lie _ _).symm
      _ = c (α.1 H • X) := congrArg c h₁
      _ = _ := c.map_smul _ _
    exact smul_left_injective ℂ
      (fun h ↦ hXne (c.injective (h.trans c.map_zero.symm))) (h₂.symm.trans he)
  refine ⟨e.trans E.indexEquiv, ?_, ?_⟩
  · intro α X Z hZ
    let Y : aC := ⟨1 ⊗ₜ[ℝ] (X : LieAlgebra.Symplectic.sp (Fin r) ℝ), 1 ⊗ₜ[ℝ] X, rfl⟩
    have hd : (d Y : LieAlgebra.Symplectic.sp (Fin r) ℂ) =
        SectionFour.symplecticRealInclusion X.val := by
      exact (SectionFour.symplecticComplexification_tmul 1 X.val).trans (one_smul _ _)
    have hZY : Z = d Y := Subtype.ext (hZ.trans hd.symm)
    rw [hZY]
    exact (hvalue (e α) Y).trans (hv α X Y rfl)
  · intro α
    rw [Equiv.trans_apply, hcor, hc]
    exact (SectionFour.symplecticComplexification_tmul 1 _).trans (one_smul _ _)

def minusculeSimpleWeight (i : Fin r) : Module.Dual ℂ 𝔥 :=
  if i.val + 1 < r then minusculeCartanCoordinate i - minusculeCartanCoordinate (Order.succ i)
  else (2 : ℂ) • minusculeCartanCoordinate i

theorem exists_minusculeBase :
    ∃ (b : (IsKilling.rootSystem 𝔥).Base) (s : b.support ≃ Fin r),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.C r (s i) (s j)) ∧
      ∀ i : b.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i) := by
  classical
  let P := IsKilling.rootSystem 𝔞
  let Q := IsKilling.rootSystem 𝔥
  obtain ⟨e, hv, hc⟩ := exists_minusculeRootEquiv (r := r)
  have hpair (α β : (𝔞).root) : P.pairingIn ℤ α β = Q.pairingIn ℤ (e α) (e β) := by
    have h := hv α (IsKilling.coroot β.1) (IsKilling.coroot (e β).1) (hc β)
    have hp : (P.pairingIn ℤ α β : ℝ) = α.1 (IsKilling.coroot β.1) :=
      P.algebraMap_pairingIn ℤ α β
    have hq : (Q.pairingIn ℤ (e α) (e β) : ℂ) = (e α).1 (IsKilling.coroot (e β).1) :=
      Q.algebraMap_pairingIn ℤ (e α) (e β)
    apply Int.cast_injective (α := ℂ)
    rw [hq, h, ← hp, Complex.ofReal_intCast]
  obtain ⟨_, b, s, hs, hcoord⟩ := exists_based_typeC_coordinates_of_symplecticLieEquiv 𝔞
    (LieEquiv.refl) (fun _ ↦ Iff.rfl)
  obtain ⟨d, hd, _⟩ := Langlands.RootData.exists_base_hasCartanType_of_pairingIn_eq
    P Q e hpair b (.C r) ((TauCeti.hasCartanType_iff _ _).mpr ⟨s, hs⟩)
  let ed : b.support ≃ d.support := e.subtypeEquiv
    (p := fun α ↦ α ∈ b.support) (q := fun β ↦ β ∈ d.support) (by
      intro α
      rw [hd]
      simp)
  have hcoordC (i : b.support) : ((e i).1 : Module.Dual ℂ 𝔥) = minusculeSimpleWeight (s i) := by
    let aC := complexifiedLieSubalgebra 𝔞
    let c := SectionFour.symplecticComplexification (I := Fin r)
    let f := c.ofSubalgebras aC 𝔥 rfl
    have hz : (((e i).1 : Module.Dual ℂ 𝔥) - minusculeSimpleWeight (s i)).comp f.toLinearMap = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul 𝔞
      intro X hX
      let Z : aC := ⟨_, hX⟩
      have hf : (f Z : LieAlgebra.Symplectic.sp (Fin r) ℂ) =
          SectionFour.symplecticRealInclusion X.val :=
        (SectionFour.symplecticComplexification_tmul 1 X.val).trans (one_smul _ _)
      have he := hv i X (f Z) hf
      change (e i).1 (f Z) - minusculeSimpleWeight (s i) (f Z) = 0
      rw [he, hcoord i X]
      simp only [minusculeSimpleWeight]
      split_ifs <;>
        simp [minusculeCartanCoordinate_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          hf, SectionFour.symplecticRealInclusion, Complex.ofReal_sub, Complex.ofReal_add,
          two_mul]
    apply sub_eq_zero.mp
    ext H
    obtain ⟨X, rfl⟩ := f.surjective H
    exact LinearMap.congr_fun hz X
  have hed (i : d.support) : e (ed.symm i).val = i.val :=
    congrArg (fun k : d.support ↦ k.val) (ed.apply_symm_apply i)
  refine ⟨d, ed.symm.trans s, ?_, ?_⟩
  · intro i j
    change Q.pairingIn ℤ i.val j.val = CartanMatrix.C r (s (ed.symm i)) (s (ed.symm j))
    exact (congrArg₂ (Q.pairingIn ℤ) (hed i) (hed j)).symm.trans
      ((hpair (ed.symm i) (ed.symm j)).symm.trans (hs (ed.symm i) (ed.symm j)))
  · intro i
    change (i.val.val : Module.Dual ℂ 𝔥) = minusculeSimpleWeight (s (ed.symm i))
    exact (congrArg Q.root (hed i)).symm.trans (hcoordC (ed.symm i))

end ClassicalFPP.SectionFive
