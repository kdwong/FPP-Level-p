import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.CompactLeviLieCartan
import ClassicalFPP.LieIrreduciblePullbackEquiv
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.SpectralPartEigenbasis
import ClassicalFPP.HighestGradingCoinvariants

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

private theorem negative_compactRootSpace_ne_bot (α : D.h.root) :
    rootSpace D.h (fun H ↦ -α.1 H) ≠ ⊥ := by
  intro he
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  have hy : (y : P.k) = 0 := by
    have hm : (y : P.k) ∈ (⊥ : LieSubmodule ℂ D.h P.k) :=
      (congrArg (fun S : LieSubmodule ℂ D.h P.k ↦ (y : P.k) ∈ S) he).mp y.property
    exact hm
  have hc : (D.coroot α : P.k) = 0 := by
    rw [← hxy, hy, lie_zero]
  have hcz : D.coroot α = 0 := Subtype.ext hc
  have hnorm := D.coroot_normalized α
  rw [hcz] at hnorm
  have hz : α.1 (0 : D.h) = 0 := by
    simpa only [LieModule.Weight.toLinear_apply] using α.1.toLinear.map_zero
  rw [hz] at hnorm
  norm_num at hnorm

/-- The negative of a compact root is a compact root. -/
theorem exists_opposite_compactRoot (α : D.h.root) :
    ∃ β : D.h.root, β.1.toLinear = -α.1.toLinear := by
  let a : Module.Dual ℂ D.h := -α.1.toLinear
  have ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥ := negative_compactRootSpace_ne_bot α
  let w : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
  have hw : w.IsNonZero := by
    intro h
    have hz := congrFun h (D.coroot α)
    change -(α.1 (D.coroot α)) = 0 at hz
    rw [D.coroot_normalized α] at hz
    norm_num at hz
  let β : D.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  exact ⟨β, rfl⟩

/-- The original negative compact roots have nonpositive parabolic
grading, by the original opposite-root brackets and weak dominance. -/
theorem compactRoot_grading_nonpositive (α : D.h.root)
    (hα : (α.1 D.positiveElement).re < 0) : (α.1 C.compactGrading).re ≤ 0 := by
  let a : Module.Dual ℂ D.h := -α.1.toLinear
  have hspace : rootSpace D.h (a : D.h → ℂ) ≠ ⊥ := negative_compactRootSpace_ne_bot α
  have hane : a ≠ 0 := by
    intro he
    have hz := LinearMap.congr_fun he (D.coroot α)
    change -(α.1 (D.coroot α)) = 0 at hz
    rw [D.coroot_normalized α] at hz
    norm_num at hz
  let aw : LieModule.Weight ℂ D.h P.k := ⟨a, hspace⟩
  have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
  let β : D.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
  have hp : 0 < (β.1 D.positiveElement).re := by
    change 0 < (a D.positiveElement).re
    simpa only [a, LinearMap.neg_apply, LieModule.Weight.toLinear_apply,
      Complex.neg_re] using neg_pos.mpr hα
  have hg := C.compactRoot_grading_nonnegative β hp
  change 0 ≤ (a C.compactGrading).re at hg
  simpa only [a, LinearMap.neg_apply, LieModule.Weight.toLinear_apply,
    Complex.neg_re, neg_nonneg] using hg

/-- Evaluation at a Cartan element nonpositive on the negative roots has
maximal real eigenvalue on a highest vector of an irreducible compact type. -/
theorem compactType_weightEvaluation_of_highestWeight
    (T : GKModule.{u} (P.compactLiePair C.ambientPoints)) (hT : T.IsIrreducible)
    (H : D.h) (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 H).re ≤ 0)
    (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = μ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0) :
    (⨆ z : ℂ, (T.action (H : P.k)).eigenspace z) = ⊤ ∧
      (T.action (H : P.k)).eigenspace (μ H) ≠ ⊥ ∧
      ∀ z : ℂ, (μ H).re < z.re →
        (T.action (H : P.k)).eigenspace z = ⊥ := by
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  letI := P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected hT
  let n₀ := positiveRootSubalgebra D.h (-D.positiveElement)
  let b₀ := nonnegativeRootSubalgebra D.h D.positiveElement
  let J := {a : D.h.root // (a.1 D.positiveElement).re < 0}
  let α : J → ℂ := fun a ↦ -(a.val.1 H)
  have hα (a : J) : 0 ≤ (α a).re := by
    simpa only [α, Complex.neg_re] using neg_nonneg.mpr
      (hneg a.val a.property)
  have hn : n₀.toSubmodule ≤
      ⨆ a : J, (LieModule.toEnd ℂ P.k P.k (H : P.k)).eigenspace (-α a) := by
    change (⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a (-D.positiveElement)).re),
      rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ _
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ ?_
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun ha x hx ↦ ?_
    by_cases hzero : rootSpace D.h (a : D.h → ℂ) = ⊥
    · have hx0 : x = 0 := by
        have hm : x ∈ rootSpace D.h (a : D.h → ℂ) := hx
        rw [hzero] at hm
        exact hm
      exact hx0 ▸ Submodule.zero_mem _
    have hane : a ≠ 0 := by intro he; simpa [he] using ha
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, hzero⟩
    have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
    let β : D.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
    let j : J := ⟨β, by
      change (a D.positiveElement).re < 0
      simpa only [map_neg, Complex.neg_re, neg_pos] using ha⟩
    apply Submodule.mem_iSup_of_mem j
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : P.k), x⁆ = (-α j) • x
    have hj : -α j = a H := by
      simp only [α, j, β, aw, LieModule.Weight.coe_weight_mk,
        LieModule.Weight.toLinear_apply, neg_neg]
    exact (C.compactRootSpace_lie_eq_smul a hx H).trans
      (congrArg (fun c : ℂ ↦ c • x) hj.symm)
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb : ∀ Y ∈ b₀, ∃ c : ℂ, T.action Y v = c • v := by
    intro Y hY
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg
    have hy : Y ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hY
    obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hs ▸ hy)
    refine ⟨μ ⟨A, hA⟩, ?_⟩
    rw [← he, map_add, LinearMap.add_apply, hpos ⟨B, hB⟩, add_zero]
    exact hcart ⟨A, hA⟩
  have hHv : T.action (H : P.k) v = μ H • v := hcart H
  have hs := negative_sup_nonnegative_rootSubalgebra_eq_top D.h D.positiveElement
  have hd := eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀ hs
    (H : P.k) α hn (μ H) v hv hHv hb
  have hm := maximalEigenspace_of_nonnegative_lowering_weights n₀ b₀ hs
    (H : P.k) α hn (μ H) v hv hHv hb hα
  exact ⟨hd, hm.1, hm.2⟩

/-- For every original compact highest vector, the actual parabolic
grading is diagonalizable and its highest-vector eigenvalue is maximal.
No native coordinates or positive Hermitian reference form is assumed. -/
theorem compactType_grading_of_highestWeight
    (T : GKModule.{u} (P.compactLiePair C.ambientPoints)) (hT : T.IsIrreducible)
    (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = μ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0) :
    (⨆ z : ℂ, (T.action Q.compactGradingElement).eigenspace z) = ⊤ ∧
      (T.action Q.compactGradingElement).eigenspace (μ C.compactGrading) ≠ ⊥ ∧
      ∀ z : ℂ, (μ C.compactGrading).re < z.re →
        (T.action Q.compactGradingElement).eigenspace z = ⊥ := by
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  rw [hG]
  exact C.compactType_weightEvaluation_of_highestWeight T hT C.compactGrading
    C.compactRoot_grading_nonpositive μ v hv hcart hpos

private theorem leviCompactType_grading_and_highest_coefficient
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ)
    (T : D.h) :
    letI := σ.action
    let A := RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      (∀ ε : ℝ, 0 ≤ ε →
        (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re = 0 ∨ (α.1 T).re ≤ -ε) →
        ∀ z : ℂ, A.eigenspace z ≠ ⊥ → z.re = (ζ T).re ∨ z.re ≤ (ζ T).re - ε) ∧
      ∃ v : Fin σ.dim → ℂ, v ≠ 0 ∧
        (∀ S, RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent S) v = ζ S • v) ∧
        (∀ x : AlgebraicGroupLieAlgebra ℂ B,
          Q.ambientPair.inclusion x ∈ (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
          RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) x v = 0) ∧
        ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (f : (Fin σ.dim → ℂ) →ₗ[ℂ] W),
          f ≠ 0 →
          (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → α.1 T = 0 ∨ (α.1 T).re < 0) →
          ∀ (r : ℂ), r.re = (ζ T).re → (∀ w, f (A w) = r • f w) →
          (∀ x : AlgebraicGroupLieAlgebra ℂ B, ⁅C.tangent T, x⁆ = 0 → ∀ w, f w = 0 →
            f (RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) x w) = 0) →
          f v ≠ 0 := by
  let V := Fin σ.dim → ℂ
  letI := σ.action
  letI : Nontrivial V := σ.simple.1
  let L := Q.l.comap P.k.incl
  let e := C.compactLeviLieEquiv
  let J := AlgebraicGroupLieAlgebra ℂ B
  letI : FiniteDimensional ℂ J := Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  let dJ := RationalComodule.lieAction (B := B) V
  letI : LieRingModule J V := LieRingModule.compLieHom V dJ
  letI : LieModule ℂ J V := LieModule.compLieHom V dJ
  letI : LieModule.IsIrreducible ℂ J V :=
    RationalComodule.lieIrreducible_of_simple_of_connected C.leviPoints C.leviConnected σ.simple
  let d := dJ.comp e.symm.toLieHom
  letI : LieRingModule L V := LieRingModule.compLieHom V d
  letI : LieModule ℂ L V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ L V := lieIrreducible_pullback_equiv e.symm
  obtain ⟨v, hv, hcart, hpositive⟩ := hζ
  let n₀ := (positiveRootSubalgebra D.h (-D.positiveElement)).comap L.incl
  let b₀ := (nonnegativeRootSubalgebra D.h D.positiveElement).comap L.incl
  let H := C.compactCartanIntoLevi T
  let A := LieAlgebra.ad ℂ L H
  let E := LieAlgebra.ad ℂ P.k (T : P.k)
  have hL : Function.Injective L.incl := Subtype.val_injective
  have hcomm (x : L) : L.incl.toLinearMap (A x) = E (L.incl x) := rfl
  have hA := LieCochain.spanning_eigenspaces_of_injective_intertwiner A E
    L.incl.toLinearMap hL hcomm (C.compactCartan_ad_isSemisimple T)
  have hCartan : D.h ≤ L.incl.range := fun x hx ↦ ⟨C.compactCartanIntoLevi ⟨x, hx⟩, rfl⟩
  have hspan := rootTriangular_comap_sup_eq_top D.h D.positiveElement L.incl hL hCartan
  have hd (T₀ : D.h) : e.symm (C.compactCartanIntoLevi T₀) = C.tangent T₀ :=
    e.injective ((e.apply_symm_apply _).trans (C.compactLeviLieEquiv_tangent T₀).symm)
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let w : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hw : w.IsNonZero := fun h ↦ hz (DFunLike.coe_injective h)
    exact D.regular ⟨w, by simpa [LieSubalgebra.root] using hw⟩ he
  have hb : ∀ x ∈ b₀, ∃ c : ℂ, d x v = c • v := by
    intro x hx
    have h := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg
    have hx' : (x : P.k) ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hx
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (h ▸ hx')
    let T₀ : D.h := ⟨y, hy⟩
    let x₀ := C.compactCartanIntoLevi T₀
    let xPos := x - x₀
    have hxPos : (xPos : P.k) = z := by
      change (x : P.k) - y = z
      rw [← he, add_sub_cancel_left]
    have hp : d xPos v = 0 := by
      apply hpositive (e.symm xPos)
      refine ⟨z, hz, ?_⟩
      rw [← C.compactLeviLieEquiv_ambient, e.apply_symm_apply, hxPos]
      rfl
    have hc : d x₀ v = ζ T₀ • v := by
      change dJ (e.symm (C.compactCartanIntoLevi T₀)) v = _
      rw [hd]
      exact hcart T₀
    refine ⟨ζ T₀, ?_⟩
    have he₀ : x₀ + xPos = x := by dsimp only [xPos]; abel
    rw [← he₀, map_add, LinearMap.add_apply, hp, add_zero]
    exact hc
  have hH : d H = dJ (C.tangent T) := by
    change dJ (e.symm (C.compactCartanIntoLevi T)) = _
    rw [hd]
  have hHv : d H v = ζ T • v := by rw [hH]; exact hcart T
  have hfull : n₀.toSubmodule ≤ ⨆ z : ℂ, A.eigenspace (-(-z)) := by
    simp only [neg_neg, hA, le_top]
  have hn (S : Set ℂ)
      (hneg : ∀ β : D.h.root, (β.1 D.positiveElement).re < 0 → β.1 T ∈ S) :
      n₀.toSubmodule ≤ ⨆ z : S, A.eigenspace (-(-z.val)) := by
    have hpart := LieCochain.spectralPart_eq_comap_of_injective A E
      L.incl.toLinearMap hL hcomm hA S
    simp only [neg_neg, iSup_subtype]
    rw [hpart]
    intro x hx
    have hneg₀ : (positiveRootSubalgebra D.h (-D.positiveElement)).toSubmodule ≤
        ⨆ z ∈ S, E.eigenspace z := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      refine iSup₂_le fun a ha y hy ↦ ?_
      by_cases ht : rootSpace D.h (a : D.h → ℂ) = ⊥
      · rw [ht] at hy
        change y ∈ (⊥ : Submodule ℂ P.k) at hy
        rw [Submodule.mem_bot] at hy
        rw [hy]
        exact Submodule.zero_mem _
      have ha₀ : a ≠ 0 := by intro he; simpa [he] using ha
      let w : LieModule.Weight ℂ D.h P.k := ⟨a, ht⟩
      let β : D.h.root := ⟨w, by
        have hw : w.IsNonZero := fun he ↦ ha₀ (DFunLike.coe_injective he)
        simpa [LieSubalgebra.root] using hw⟩
      have hβ : (β.1 D.positiveElement).re < 0 := by
        change (a D.positiveElement).re < 0
        simpa only [map_neg, Complex.neg_re, neg_pos] using ha
      exact Submodule.mem_iSup_of_mem (a T)
        (Submodule.mem_iSup_of_mem (hneg β hβ)
          (Module.End.mem_eigenspace_iff.mpr (C.compactRootSpace_lie_eq_smul a hy T)))
    exact hneg₀ hx
  refine ⟨?_, ?_, v, hv, hcart, hpositive, ?_⟩
  · change (⨆ z : ℂ, (dJ (C.tangent T)).eigenspace z) = ⊤
    rw [← hH]
    exact eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀ hspan H
      (fun z : ℂ ↦ -z) hfull (ζ T) v hv hHv hb
  · intro ε hε hneg z hz
    change (dJ (C.tangent T)).eigenspace z ≠ ⊥ at hz
    rw [← hH] at hz
    obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    let S : Set ℂ := {z | z.re = 0 ∨ z.re ≤ -ε}
    have hα (u : S) : (-u.val).re = 0 ∨ ε ≤ (-u.val).re := by
      rcases u.property with hu | hu
      · exact Or.inl (by rw [Complex.neg_re, hu, neg_zero])
      · exact Or.inr (by rw [Complex.neg_re]; linarith)
    exact realPart_eq_or_le_sub_of_lowering_gap n₀ b₀ hspan H
      (fun z : S ↦ -z.val) (hn S hneg) (ζ T) v hv hHv hb ε hε hα
      z y hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · intro W _ _ f hf hneg r hr hgrade hstable
    let S : Set ℂ := {z | z = 0 ∨ z.re < 0}
    have hα (z : S) : -z.val = 0 ∨ 0 < (-z.val).re := by
      rcases z.property with hz | hz
      · exact Or.inl (by rw [hz, neg_zero])
      · exact Or.inr (by simpa only [Complex.neg_re] using neg_pos.mpr hz)
    apply map_highest_ne_zero_of_grading n₀ b₀ hspan H
      (fun z : S ↦ -z.val) (hn S hneg) (ζ T) v hv hHv hb hα f hf r hr
    · intro y
      change f (d H y) = _
      rw [hH]
      exact hgrade y
    · intro X hX y hy
      have he : ⁅C.tangent T, e.symm X⁆ = 0 := by
        rw [← hd T, ← e.symm.map_lie, show ⁅C.compactCartanIntoLevi T, X⁆ = 0 from hX, map_zero]
      exact hstable (e.symm X) he y hy

/-- Every original Cartan direction acts diagonally on a compact Levi
type. In a weakly dominant direction its highest vector gives a maximal
real eigenvalue. -/
theorem leviCompactType_eigenspaces_and_highestWeight_bound
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ)
    (T : D.h) :
    letI := σ.action
    let A := RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      ((∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0) →
        ∀ z : ℂ, (ζ T).re < z.re → A.eigenspace z = ⊥) := by
  letI := σ.action
  let E := C.leviCompactType_grading_and_highest_coefficient σ ζ hζ T
  refine ⟨E.1, fun hneg z hz ↦ ?_⟩
  by_contra hn
  rcases E.2.1 0 le_rfl (fun α hα ↦ Or.inr (by simpa using hneg α hα)) z hn with he | he
  · exact (ne_of_gt hz) he
  · exact (not_le_of_gt hz) (by simpa using he)

/-- No compact Cartan weight has a real grading strictly between the
highest grading and the first permitted decrease by a compact root. -/
theorem leviCompactType_grading_gap
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ)
    (T : D.h) (ε : ℝ) (hε : 0 ≤ ε)
    (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re = 0 ∨ (α.1 T).re ≤ -ε)
    (z : ℂ) (v : Fin σ.dim → ℂ) (hv : v ≠ 0)
    (he : letI := σ.action
      RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T) v = z • v) :
    z.re = (ζ T).re ∨ z.re ≤ (ζ T).re - ε := by
  letI := σ.action
  have hz : (RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T)).eigenspace z ≠ ⊥ := by
    intro heq
    have hm := Module.End.mem_eigenspace_iff.mpr he
    rw [heq, Submodule.mem_bot] at hm
    exact hv hm
  exact (C.leviCompactType_grading_and_highest_coefficient σ ζ hζ T).2.1 ε hε hneg z hz

include C in
/-- Every positive eigenspace for the chosen compact Cartan element is
contained in the positive compact root subalgebra. -/
theorem compactCartan_positive_eigenspace_le (z : ℂ) (hz : 0 < z.re) :
    (LieAlgebra.ad ℂ P.k (D.positiveElement : P.k)).eigenspace z ≤
      (positiveRootSubalgebra D.h D.positiveElement).toSubmodule := by
  let E := LieAlgebra.ad ℂ P.k (D.positiveElement : P.k)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ D.h // a D.positiveElement = t},
    (rootSpace D.h (a.val : D.h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (C.compactRootSpace_lie_eq_smul a.val hx D.positiveElement).trans
      (congrArg (fun c : ℂ ↦ c • x) a.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ D.h P.k)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ D.h // b D.positiveElement = a D.positiveElement} ↦
      (rootSpace D.h (b.val : D.h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans (le_iSup V _)
  have he : V z = E.eigenspace z :=
    congrFun ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z
  change E.eigenspace z ≤ _
  rw [← he]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun a ↦ le_iSup_of_le a.val (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)

/-- A nonzero coefficient supported in the highest Cartan degree and
whose kernel is stable under the centralizer detects an original
compact Levi highest vector. -/
theorem exists_leviHighestVector_nonzero_of_coefficient
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ)
    (T : D.h) {W : Type u} [AddCommGroup W] [Module ℂ W]
    (f : (Fin σ.dim → ℂ) →ₗ[ℂ] W) (hf : f ≠ 0)
    (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → α.1 T = 0 ∨ (α.1 T).re < 0)
    (r : ℂ) (hr : r.re = (ζ T).re) (hgrade : letI := σ.action
      ∀ w, f (RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T) w) = r • f w)
    (hstable : letI := σ.action
      ∀ x : AlgebraicGroupLieAlgebra ℂ B, ⁅C.tangent T, x⁆ = 0 → ∀ w, f w = 0 →
        f (RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) x w) = 0) :
    letI := σ.action
    ∃ v : Fin σ.dim → ℂ, f v ≠ 0 ∧
      (∀ S, RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent S) v = ζ S • v) ∧
      ∀ x : AlgebraicGroupLieAlgebra ℂ B,
        Q.ambientPair.inclusion x ∈ (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
        RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) x v = 0 := by
  obtain ⟨v, _, hcart, hpos, hfv⟩ :=
    (C.leviCompactType_grading_and_highest_coefficient σ ζ hζ T).2.2
  exact ⟨v, hfv f hf hneg r hr hgrade hstable, hcart, hpos⟩

/-- The maximal real eigenvalue in a weakly dominant original Cartan
direction is given by the compact Levi highest weight. -/
theorem leviCompactType_weightEvaluation_of_highestWeight
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ)
    (T : D.h) (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0) :
    letI := σ.action
    let A := RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      ∀ z : ℂ, (ζ T).re < z.re → A.eigenspace z = ⊥ := by
  have h := C.leviCompactType_eigenspaces_and_highestWeight_bound σ ζ hζ T
  exact ⟨h.1, h.2 hneg⟩

/-- A compact Levi type has a simultaneous basis for the original
compact Cartan. In every weakly dominant direction, all real basis
weights are bounded above by the highest weight. -/
theorem exists_leviCompactType_CartanEigenbasis
    (σ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight σ ζ) :
    letI := σ.action
    ∃ (J : Type u) (b : Module.Basis J ℂ (Fin σ.dim → ℂ)) (w : D.h → J → ℂ),
      (∀ T j, RationalComodule.lieAction (B := B) (Fin σ.dim → ℂ) (C.tangent T) (b j) = w T j • b j) ∧
      ∀ (T : D.h), (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0) →
        ∀ j, (w T j).re ≤ (ζ T).re := by
  let V := Fin σ.dim → ℂ
  letI := σ.action
  let d := RationalComodule.lieAction (B := B) V
  let f : D.h → Module.End ℂ V := fun T ↦ d (C.tangent T)
  have hcomm : Pairwise fun S T ↦ Commute (f S) (f T) := by
    intro S T _
    change Commute (d (C.tangent S)) (d (C.tangent T))
    rw [commute_iff_lie_eq, ← LieHom.map_lie]
    have hst : ⁅S, T⁆ = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change ⁅((S : P.k) : ℂ ⊗[ℝ] g₀), ((T : P.k) : ℂ ⊗[ℝ] g₀)⁆ = 0
      rw [← C.include_eq S, ← C.include_eq T]
      exact congrArg Subtype.val
        (trivial_lie_zero Q.C.h Q.C.h (C.includeCompact S) (C.includeCompact T))
    let e := C.compactLeviLieEquiv
    have he : ⁅C.tangent S, C.tangent T⁆ = 0 := by
      apply e.injective
      change C.compactLeviLieEquiv ⁅C.tangent S, C.tangent T⁆ = C.compactLeviLieEquiv 0
      rw [LieEquiv.map_lie, map_zero, C.compactLeviLieEquiv_tangent, C.compactLeviLieEquiv_tangent,
        ← C.compactCartanIntoLevi.map_lie, hst, map_zero]
    rw [he, map_zero]
  have hdiag (T : D.h) := (C.leviCompactType_eigenspaces_and_highestWeight_bound σ ζ hζ T).1
  obtain ⟨J, b, w, hb, _⟩ := LieCochain.exists_jointEigenbasis_of_surjective_intertwiner
    f f LinearMap.id Function.surjective_id (fun _ _ ↦ rfl) hcomm hdiag
  let b' := b.reindex (Equiv.ulift.{u}).symm
  have hb' (j : ULift.{u} J) : b' j = b j.down := by simp [b']
  refine ⟨ULift.{u} J, b', fun T j ↦ w T j.down, ?_, fun T hneg j ↦ le_of_not_gt ?_⟩
  · intro T j
    change f T (b' j) = w T j.down • b' j
    rw [hb']
    exact hb T j.down
  intro hj
  have hv : b j.down ∈ (f T).eigenspace (w T j.down) := Module.End.mem_eigenspace_iff.mpr (hb T j.down)
  rw [(C.leviCompactType_eigenspaces_and_highestWeight_bound σ ζ hζ T).2 hneg _ hj,
    Submodule.mem_bot] at hv
  exact b.ne_zero j.down hv

end ClassicalFPP.BottomLayerCartan
