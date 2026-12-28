import ClassicalFPP.NormalizedCoinductionFiniteEvaluation
import ClassicalFPP.RadicalRootBasisMatching
import ClassicalFPP.RationalLieAction
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Ordered

noncomputable section

set_option quotPrecheck false

open Langlands.RealCoveringGroups LieAlgebra TauCeti.Comodule
open ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.oppositeRadical
local notation "U" => _root_.UniversalEnvelopingAlgebra ℂ L
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι ℂ
local notation "c" => Q.oppositeRadicalCoaction
local notation "cU" => Q.oppositeRadicalEnvelopingCoaction
local notation "E" => Q.oppositeRadicalPBWSubcomodule C.leviPoints
local notation "Neg" => {α : Q.C.h.root // (α.1 Q.grading).re < 0}

local instance : TauCeti.Comodule ℂ B L := c
local instance : TauCeti.Comodule ℂ B U := cU

private theorem exists_oppositeRadicalRootBasis :
    ∃ b : Module.Basis Neg ℂ L,
      ∀ α : Neg, (b α : 𝔤) ∈ rootSpace Q.C.h (α.1.1 : Q.C.h → ℂ) := by
  apply exists_basis_of_complex_rootSpaces Q.C.h Subtype.val Subtype.val_injective
    (L).toSubmodule
  rw [Q.oppositeRadical_eq_gradingPart, Q.gradingPart_eq_rootSum]
  apply le_antisymm
  · apply iSup₂_le
    intro a ha
    change (a Q.grading).re < 0 at ha
    by_cases hz : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
    · rw [hz, LieSubmodule.bot_toSubmodule]
      exact bot_le
    · let aw : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨a, hz⟩
      have hn : aw.IsNonZero := by
        intro he
        have hg : a Q.grading = 0 := congrFun he Q.grading
        simpa [hg] using ha
      let α : Q.C.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hn⟩
      exact le_iSup (fun j : Neg ↦
        (rootSpace Q.C.h (j.1.1 : Q.C.h → ℂ)).toSubmodule) ⟨α, ha⟩
  · exact iSup_le fun j : Neg ↦ le_iSup_of_le (j.1.1 : Module.Dual ℂ Q.C.h)
      (le_iSup_of_le j.2 le_rfl)

private theorem oppositeRadical_lieAction_coe
    (d : AlgebraicGroupLieAlgebra ℂ B) (x : L) :
    (lieAction (B := B) L d x : 𝔤) = ⁅Q.ambientPair.inclusion d, (x : 𝔤)⁆ := by
  letI := Q.ambientPair.adjoint
  let j : Hom ℂ B L 𝔤 := ⟨(L).incl.toLinearMap, Q.oppositeRadical_adjoint⟩
  have hj : (lieAction (B := B) L d x : 𝔤) =
      coactComponent (tangentFunctional B d) (x : 𝔤) :=
    (differential_natural d j x).symm
  exact hj.trans (Q.ambient_adjoint_differential d x)

private theorem oppositeRadicalEnveloping_lieAction_ι
    (d : AlgebraicGroupLieAlgebra ℂ B) (x : L) :
    lieAction (B := B) U d (ι x) = ι (lieAction (B := B) L d x) := by
  let j : Hom ℂ B L U :=
    ⟨(ι : L →ₗ⁅ℂ⁆ U).toLinearMap,
      (EnvelopingCoaction.algebraMap_comp_ι c Q.oppositeRadical_preservesBracket).symm⟩
  exact differential_natural d j x

private theorem oppositeRadicalEnveloping_lieAction_mul
    (d : AlgebraicGroupLieAlgebra ℂ B) (a b : U) :
    lieAction (B := B) U d (a * b) =
      lieAction (B := B) U d a * b + a * lieAction (B := B) U d b := by
  let F := EnvelopingCoaction.algebraMap c Q.oppositeRadical_preservesBracket
  change LinearMap.tensorComponent (tangentFunctional B d) (F (a * b)) = _
  rw [map_mul, tangent_component_mul]
  change lieAction (B := B) U d a *
      LinearMap.tensorComponent Coalgebra.counit ((cU).coact b) +
    LinearMap.tensorComponent Coalgebra.counit ((cU).coact a) *
      lieAction (B := B) U d b = _
  rw [counit_component, counit_component]

private theorem oppositeRadicalEnveloping_lieAction_one
    (d : AlgebraicGroupLieAlgebra ℂ B) :
    lieAction (B := B) U d (1 : U) = 0 := by
  let F := EnvelopingCoaction.algebraMap c Q.oppositeRadical_preservesBracket
  change LinearMap.tensorComponent (tangentFunctional B d) (F 1) = 0
  rw [map_one]
  change LinearMap.tensorComponent (tangentFunctional B d) ((1 : U) ⊗ₜ[ℂ] (1 : B)) = 0
  rw [LinearMap.tensorComponent_tmul]
  change Coalgebra.counit (d.val 1) • (1 : U) = 0
  simp

private theorem oppositeRadicalRoot_to_radicalRoot (α : Neg) :
    ∃ β : Q.RadicalRoot, C.root β.val = -C.root α.val := by
  let w := -α.val.val
  have hw : w.IsNonZero := (Q.C.h.isNonZero_coe_root α.val).neg
  let β : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  have hβ : 0 < (β.1 Q.grading).re := by
    change 0 < (-(α.val.val Q.grading)).re
    rw [Complex.neg_re]
    exact neg_pos.mpr α.property
  refine ⟨⟨β, hβ⟩, ?_⟩
  ext H
  rfl

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Cartan weights of a bounded opposite-nilradical PBW
subcomodule are negatives of bounded sums of restricted radical roots. -/
theorem exists_oppositeRadicalPBW_weightBasis (m : ℕ) :
    ∃ (I : Type u) (b : Module.Basis I ℂ (E m)) (roots : I → List Q.RadicalRoot),
      ∀ i, (roots i).length ≤ m ∧
        ∀ H : D.h, lieAction (B := B) (E m) (C.tangent H) (b i) =
          -(((roots i).map fun α ↦ C.root α.val).sum H) • b i := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_oppositeRadicalRootBasis (Q := Q)
  letI : Fintype Neg := Fintype.ofFinite Neg
  letI : LinearOrder Neg := LinearOrder.lift'
    (Fintype.equivFin Neg) (Fintype.equivFin Neg).injective
  choose negToPos hnegToPos using C.oppositeRadicalRoot_to_radicalRoot
  let wordWeight (l : List Neg) : C.Weight := (l.map fun a ↦ C.root (negToPos a).val).sum
  let mon := pbwMonomial ℂ L b₀
  have hroot (H : D.h) (i : Neg) :
      lieAction (B := B) L (C.tangent H) (b₀ i) = -(C.root (negToPos i).val H) • b₀ i := by
    apply Subtype.ext
    rw [oppositeRadical_lieAction_coe (Q := Q)]
    have hinc : Q.ambientPair.inclusion (C.tangent H) = (C.includeCompact H : 𝔤) := by
      exact ((DFunLike.congr_fun Q.levi_inclusion (C.tangent H)).symm.trans
        (C.tangent_eq H)).trans (C.include_eq H).symm
    have hχ : i.val.val (C.includeCompact H) = -(C.root (negToPos i).val H) := by
      change C.root i.val H = _
      rw [hnegToPos i, LinearMap.neg_apply, neg_neg]
    rw [hinc]
    calc
      _ = i.val.val (C.includeCompact H) • (b₀ i : 𝔤) :=
        IsKilling.lie_eq_smul_of_mem_rootSpace (hb₀ i) (C.includeCompact H)
      _ = _ := congrArg (fun z : ℂ ↦ z • (b₀ i : 𝔤)) hχ
  have hmon (H : D.h) (l : List Neg) :
      lieAction (B := B) U (C.tangent H) (mon l) = -(wordWeight l H) • mon l := by
    induction l with
    | nil =>
      change lieAction (B := B) U (C.tangent H) (mon []) = _
      rw [show mon [] = 1 from rfl, oppositeRadicalEnveloping_lieAction_one (Q := Q)]
      simp [wordWeight]
    | cons i l ih =>
      change lieAction (B := B) U (C.tangent H) (ι (b₀ i) * mon l) =
        -(wordWeight (i :: l) H) • (ι (b₀ i) * mon l)
      rw [oppositeRadicalEnveloping_lieAction_mul (Q := Q),
        oppositeRadicalEnveloping_lieAction_ι (Q := Q), hroot, map_smul, ih,
        smul_mul_assoc, mul_smul_comm, ← add_smul]
      simp only [wordWeight, List.map_cons, List.sum_cons, LinearMap.add_apply, neg_add]
  let W := orderedPBWMonomials ℂ L b₀ m
  have hspan : Submodule.span ℂ W = pbwFiltration ℂ L m :=
    span_orderedPBWMonomials_eq_pbwFiltration ℂ L b₀ b₀.span_eq m
  let S : Set (E m) := { a | (a : U) ∈ W }
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    have hmap : pbwFiltration ℂ L m ≤
        (Submodule.span ℂ S).map ((E m).toSubmodule.subtype) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      intro a ha
      have ha' := orderedPBWMonomials_subset_pbwFiltration ℂ L b₀ m ha
      exact ⟨⟨a, ha'⟩, Submodule.subset_span ha, rfl⟩
    intro a _
    obtain ⟨x, hx, hx'⟩ := hmap a.property
    exact (Subtype.ext hx' : x = a) ▸ hx
  let I := ↥((linearIndepOn_empty ℂ (id : (E m) → E m)).extend (Set.empty_subset S))
  let b : Module.Basis I ℂ (E m) := Module.Basis.ofSpan hS
  have hb (i : I) : (b i : U) ∈ W := Module.Basis.ofSpan_subset hS (Set.mem_range_self i)
  choose l hsorted hlen hl using hb
  refine ⟨I, b, fun i ↦ (l i).map negToPos, fun i ↦ ⟨by simpa using hlen i, ?_⟩⟩
  intro H
  let j := TauCeti.Subcomodule.subtype (E m)
  apply Subtype.ext
  change j (lieAction (B := B) (E m) (C.tangent H) (b i)) =
    -((((l i).map negToPos).map fun a ↦ C.root a.val).sum H) • j (b i)
  have hj : j (lieAction (B := B) (E m) (C.tangent H) (b i)) =
      lieAction (B := B) U (C.tangent H) (j (b i)) :=
    (differential_natural (C.tangent H) j (b i)).symm
  rw [hj]
  change lieAction (B := B) U (C.tangent H) (b i : U) =
    -((((l i).map negToPos).map fun a ↦ C.root a.val).sum H) • (b i : U)
  rw [← hl i]
  simpa only [wordWeight, List.map_map, Function.comp_def] using hmon H (l i)

end ClassicalFPP.BottomLayerCartan
