import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.FiniteCompactCoefficientInduction
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.LeviCartanTriangular
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

noncomputable section

open CategoryTheory LieAlgebra LieModule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement

/-- The compact highest-weight equations, allowing the zero vector. -/
def IsCompactHighestVector (T : Representations.{u} K) (μ : C.Weight) (v : T.V) : Prop :=
  (∀ H : D.h, T.action (H : P.k) v = μ H • v) ∧
    ∀ Y : N₊, T.action (Y : P.k) v = 0

/-- A compact pair morphism preserves the highest-weight equations. -/
theorem compactHighestVector_map {T W : Representations.{u} K} (f : T ⟶ W)
    {μ : C.Weight} {v : T.V} (hv : C.IsCompactHighestVector T μ v) :
    C.IsCompactHighestVector W μ (Representations.linearMap f v) := by
  have h (x : P.k) : Representations.linearMap f (T.action x v) = W.action x (Representations.linearMap f v) :=
    (Representations.morphism_intertwines f).1 x v
  exact ⟨fun H ↦ (h H).symm.trans (by rw [hv.1 H, map_smul]),
    fun Y ↦ (h Y).symm.trans (by rw [hv.2 Y, map_zero])⟩

private theorem compactHighestVector_of_injective_map {T W : Representations.{u} K} (f : T ⟶ W)
    (hf : Function.Injective (Representations.linearMap f)) {μ : C.Weight} {v : T.V}
    (hv : C.IsCompactHighestVector W μ (Representations.linearMap f v)) :
    C.IsCompactHighestVector T μ v := by
  have h (x : P.k) : Representations.linearMap f (T.action x v) = W.action x (Representations.linearMap f v) :=
    (Representations.morphism_intertwines f).1 x v
  exact ⟨fun H ↦ hf (by rw [h, hv.1 H, map_smul]),
    fun Y ↦ hf (by rw [h, hv.2 Y, map_zero])⟩

private theorem compactHighestVector_sub {T : Representations.{u} K} {μ : C.Weight}
    {v w : T.V} (hv : C.IsCompactHighestVector T μ v) (hw : C.IsCompactHighestVector T μ w) :
    C.IsCompactHighestVector T μ (v - w) :=
  ⟨fun H ↦ by rw [map_sub, hv.1 H, hw.1 H, smul_sub],
    fun Y ↦ by rw [map_sub, hv.2 Y, hw.2 Y, sub_zero]⟩

/-- Two irreducible compact joint modules with the same highest weight
are isomorphic by a map carrying the specified highest vectors to
one another. -/
theorem exists_compactMorphism_of_same_highestVector
    {T W : Representations.{u} K} (hT : T.IsIrreducible) (hW : W.IsIrreducible)
    (μ : C.Weight) {v : T.V} {w : W.V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvμ : C.IsCompactHighestVector T μ v) (hwμ : C.IsCompactHighestVector W μ w) :
    ∃ f : T ⟶ W, Representations.linearMap f v = w := by
  letI : LieRingModule P.k T.V := LieRingModule.compLieHom _ T.action
  letI : LieModule ℂ P.k T.V := LieModule.compLieHom _ T.action
  letI : LieRingModule P.k W.V := LieRingModule.compLieHom _ W.action
  letI : LieModule ℂ P.k W.V := LieModule.compLieHom _ W.action
  letI : LieModule.IsIrreducible ℂ P.k T.V :=
    P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected hT
  letI : LieModule.IsIrreducible ℂ P.k W.V :=
    P.compactType_lieIrreducible_of_connected C.ambientPoints W C.ambientConnected hW
  let H := D.positiveElement
  let n := positiveRootSubalgebra D.h (-H)
  let b := nonnegativeRootSubalgebra D.h H
  let α : {a : ℂ // 0 < a.re} → ℂ := Subtype.val
  have hn : n.toSubmodule ≤
      ⨆ j : {a : ℂ // 0 < a.re}, (LieModule.toEnd ℂ P.k P.k (H : P.k)).eigenspace (-α j) := by
    simp only [n, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    let j : {a : ℂ // 0 < a.re} := ⟨-a H, by simpa only [map_neg] using ha⟩
    apply Submodule.mem_iSup_of_mem j
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : P.k), x⁆ = -(-a H) • x
    rw [neg_neg]
    exact C.compactRootSpace_lie_eq_smul a hx H
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb : ∀ Y ∈ b, ∃ z : ℂ, ⁅Y, v⁆ = z • v ∧ ⁅Y, w⁆ = z • w := by
    intro Y hY
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h H hreg
    have hY' : Y ∈ b.toSubmodule := hY
    obtain ⟨Y₀, hY₀, Ypos, hYpos, hsum⟩ := Submodule.mem_sup.mp (hs ▸ hY')
    let Yh : D.h := ⟨Y₀, hY₀⟩
    refine ⟨μ Yh, ?_, ?_⟩
    · change T.action Y v = _
      rw [← hsum, map_add, LinearMap.add_apply, hvμ.1 Yh, hvμ.2 ⟨Ypos, hYpos⟩, add_zero]
    · change W.action Y w = _
      rw [← hsum, map_add, LinearMap.add_apply, hwμ.1 Yh, hwμ.2 ⟨Ypos, hYpos⟩, add_zero]
  obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_highestWeight n b
    (negative_sup_nonnegative_rootSubalgebra_eq_top D.h H) (H : P.k)
    α (fun j ↦ j.property) hn (μ H) v w hv hw (hvμ.1 H) (hwμ.1 H) hb
  letI := T.coaction
  letI := W.coaction
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hcol := colinear_of_lieIntertwining_of_connected C.ambientPoints C.ambientConnected
    e.toLinearEquiv.toLinearMap (fun Y x ↦ by
      change e (TauCeti.Comodule.coactComponent (tangentFunctional A Y) x) =
        TauCeti.Comodule.coactComponent (tangentFunctional A Y) (e x)
      calc
        _ = e (T.action ((K).inclusion Y) x) :=
          congrArg (fun z : T.V ↦ e z) (LinearMap.congr_fun (T.differential Y) x).symm
        _ = W.action ((K).inclusion Y) (e x) := e.map_lie ((K).inclusion Y) x
        _ = _ := LinearMap.congr_fun (W.differential Y) (e x))
  exact ⟨Representations.ofMap e.toLinearEquiv.toLinearMap
    ⟨fun Y x ↦ e.map_lie Y x, hcol.symm⟩, he⟩

/-- An arbitrary highest vector of the specified weight in a rational
compact module is the image of the specified highest vector of the
irreducible compact type. -/
theorem exists_compactMorphism_of_highestVector
    (hred : IsLinearlyReductive.{u} A) {T : Representations.{u} K} [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) {v : T.V} (hv : v ≠ 0)
    (hvμ : C.IsCompactHighestVector T μ v) (W : Representations.{u} K) (w : W.V)
    (hwμ : C.IsCompactHighestVector W μ w) :
    ∃ f : T ⟶ W, Representations.linearMap f v = w := by
  let PropW (Z : Representations.{u} K) := ∀ z : Z.V, C.IsCompactHighestVector Z μ z →
    ∃ f : T ⟶ Z, Representations.linearMap f v = z
  have hfull := P.compactLiePair_full C.ambientPoints
  letI := W.coaction
  obtain ⟨S, hS, hwS⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℂ) (C := A) w
  let V := W.stableSubmoduleOfFullCompact hfull S
  let i : V.asGK ⟶ W := Representations.ofMap V.inclusion V.inclusion_intertwines
  letI : FiniteDimensional ℂ V.asGK.V := hS
  have hV : PropW V.asGK := by
    refine Representations.finite_compact_coefficient_induction hfull hred W PropW
      ?_ ?_ ?_ V.asGK i Subtype.val_injective
    · intro Z hZ z _
      exact ⟨0, hZ.elim _ _⟩
    · intro Z _ hnt hs _ _ z hz
      by_cases hz₀ : z = 0
      · exact ⟨0, by simp [hz₀]⟩
      exact C.exists_compactMorphism_of_same_highestVector hT
        ⟨hnt, fun S _ ↦ hs S⟩ μ hv hz₀ hvμ hz
    · intro Z R hR hquot z hz
      let j : R.asGK ⟶ Z := Representations.ofMap R.inclusion R.inclusion_intertwines
      let q : Z ⟶ R.quotientGK := Representations.ofMap R.projection R.projection_intertwines
      obtain ⟨f, hf⟩ := hquot (Representations.linearMap q z) (C.compactHighestVector_map q hz)
      letI := T.coaction
      letI := Z.coaction
      letI := R.quotientGK.coaction
      let q₀ := Representations.toComoduleHom (Representations.morphism_intertwines q)
      obtain ⟨k₀, hk₀⟩ := postcompose_surjective hred q₀ R.carrier.carrier.mkQ_surjective
        (Representations.toComoduleHom (Representations.morphism_intertwines f))
      let k : T ⟶ Z := Representations.ofMap k₀.toLinearMap
        (Representations.intertwines_of_full_compact hfull _ k₀.map_coact)
      have hk : Representations.linearMap q (Representations.linearMap k v) = Representations.linearMap f v :=
        DFunLike.congr_fun hk₀ v
      have hzR : z - Representations.linearMap k v ∈ R.carrier := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change Representations.linearMap q (z - Representations.linearMap k v) = 0
        rw [map_sub, hk, hf, sub_self]
      let zR : R.asGK.V := ⟨_, hzR⟩
      have hhighest : C.IsCompactHighestVector R.asGK μ zR :=
        C.compactHighestVector_of_injective_map j Subtype.val_injective
          (C.compactHighestVector_sub hz (C.compactHighestVector_map k hvμ))
      obtain ⟨l, hl⟩ := hR zR hhighest
      refine ⟨l ≫ j + k, ?_⟩
      change Representations.linearMap j (Representations.linearMap l v) + Representations.linearMap k v = z
      rw [hl]
      exact sub_add_cancel _ _
  let w' : V.asGK.V := ⟨w, hwS⟩
  obtain ⟨f, hf⟩ := hV w'
    (C.compactHighestVector_of_injective_map i Subtype.val_injective hwμ)
  exact ⟨f ≫ i, congrArg (Representations.linearMap i) hf⟩

end ClassicalFPP.BottomLayerCartan
