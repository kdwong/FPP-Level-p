import ClassicalFPP.AdjointRootMultiplicityComparison
import ClassicalFPP.CompactCohomologyExteriorCost
import ClassicalFPP.CompactNilradicalCohomologyMaps
import ClassicalFPP.CompactLeviLieCartan
import ClassicalFPP.HighestTensorComponent
import ClassicalFPP.TransverseRadicalWeightBasis
import ClassicalFPP.NoncompactRadicalWeightBasis
import ClassicalFPP.CompactTypeDescent

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup C.ambientPoints))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement
local notation "N" => P.k.comap Q.u.incl
local notation "Tq" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r Tq
local notation "M" => fun r ↦ Module.Dual ℂ (E r)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ K)
local notation "J" => Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints Y
local notation "cT" => Q.transverseRadicalCoaction C.leviPoints C.ambientPoints
local notation "cM" => Q.transverseExteriorDualCoaction C.leviPoints C.ambientPoints

private local instance exteriorFinite (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ Tq).exteriorPower r)

private theorem tensorLie_eq_of_differentiated_factors
    {B₁ g V W : Type*} [CommRing B₁] [HopfAlgebra ℂ B₁]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [TauCeti.Comodule ℂ B₁ V] [TauCeti.Comodule ℂ B₁ W]
    [LieRingModule g V] [LieModule ℂ g V] [LieRingModule g W] [LieModule ℂ g W]
    (x : g) (y : AlgebraicGroupLieAlgebra ℂ B₁)
    (hv : ∀ v : V, ⁅x, v⁆ = lieAction (B := B₁) V y v)
    (hw : ∀ w : W, ⁅x, w⁆ = lieAction (B := B₁) W y w)
    (z : V ⊗[ℂ] W) :
    ⁅x, z⁆ = lieAction (B := B₁) (V ⊗[ℂ] W) y z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [lie_add, map_add, ha, hb]
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, hv, hw]
    exact (differential_tensor y a b).symm

set_option maxHeartbeats 6800000 in
/-- A nonzero map from a compact Levi type into a transverse exterior
dual tensored with compact nilradical cohomology yields a highest-weight
line in the cohomology with the exterior weight added back. -/
theorem compactNilradicalCohomology_highestWeight_of_exterior_map
    (n r : ℕ) (ξ : C.Weight)
    {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I ℂ Q.noncompactRadicalSubspace) (a : I → C.Weight)
    (hb : ∀ (j : I) (H : D.h),
      ⁅(C.includeCompact H : 𝔤),
        (((b j : Q.noncompactRadicalSubspace) : Q.u) : 𝔤)⁆ =
        a j H • (((b j : Q.noncompactRadicalSubspace) : Q.u) : 𝔤))
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f ≠ 0 →
      ∃ (s : Set.powersetCard I r) (u : ((J).cohomology n).V), u ≠ 0 ∧
        (∀ H : D.h, ((J).cohomology n).action
          ((Q.compactLeviTangentLieEquiv C.ambientPoints).symm (C.compactCartanIntoLevi H)) u =
          (ξ + ∑ j ∈ s.val, a j) H • u) ∧
        (∀ x : L, (x : K) ∈ N₊ → ((J).cohomology n).action
          ((Q.compactLeviTangentLieEquiv C.ambientPoints).symm x) u = 0) := by
  dsimp only
  classical
  let _ := τ.action
  let _ := cM r
  let _ := ((J).cohomology n).coaction
  let _ := cT
  let _ := exteriorPowerComodule (cT) r
  intro f hf
  have hfi : Function.Injective f :=
    simple_hom_injective τ.action (tensor ℂ B (M r) ((J).cohomology n).V) τ.simple.2 f
      (fun hz ↦ hf (Hom.ext fun x ↦ LinearMap.congr_fun hz x))
  obtain ⟨w, hw, hwt, hwp⟩ := hτ
  let EB := (b.map Q.transverseRadicalEquivNoncompact.symm).exteriorPower r
  let DB : Module.Basis (Set.powersetCard I r) ℂ (Module.Dual ℂ (M r)) :=
    EB.map (Module.evalEquiv ℂ (E r))
  let H₀ := (J).cohomology n
  let e := C.compactLeviLieEquiv
  let dM := (lieAction (B := B) (M r)).comp e.symm.toLieHom
  let dH := H₀.action.comp (Q.compactLeviTangentLieEquiv C.ambientPoints).symm.toLieHom
  letI : LieRingModule L (M r) := LieRingModule.compLieHom _ dM
  letI : LieModule ℂ L (M r) := LieModule.compLieHom _ dM
  letI : LieRingModule L H₀.V := LieRingModule.compLieHom _ dH
  letI : LieModule ℂ L H₀.V := LieModule.compLieHom _ dH
  let hL := C.compactCartanInLeviAlgebra
  let jH := C.compactCartanInLeviEquiv
  let nL := (N₊).comap (L).incl
  let ψ : Module.Dual ℂ hL := ξ.comp jH.symm.toLinearMap
  let aL (s : Set.powersetCard I r) : Module.Dual ℂ hL :=
    (∑ i ∈ s.val, a i).comp jH.symm.toLinearMap
  have hH (x : L) : (Q.compactLeviTangentPair C.ambientPoints C.leviPoints).inclusion (e.symm x) =
      (Q.compactLeviTangentLieEquiv C.ambientPoints).symm x := by
    apply (Q.compactLeviTangentLieEquiv C.ambientPoints).injective
    exact e.apply_symm_apply x
  have hDiffH (x : L) (w : H₀.V) : dH x w = lieAction (B := B) H₀.V (e.symm x) w := by
    have he := LinearMap.congr_fun (H₀.differential (e.symm x)) w
    have hi := congrArg (fun t ↦ H₀.action t w) (hH x)
    exact hi.symm.trans he
  have hLie (x : L) (z : (M r) ⊗[ℂ] H₀.V) :
      ⁅x, z⁆ = lieAction (B := B) ((M r) ⊗[ℂ] H₀.V) (e.symm x) z :=
    tensorLie_eq_of_differentiated_factors x (e.symm x) (fun _ ↦ rfl) (hDiffH x) z

  have hfLie (x : L) : ⁅x, f w⁆ = f (lieAction (B := B) (Fin τ.dim → ℂ) (e.symm x) w) :=
    (hLie x (f w)).trans (differential_natural (e.symm x) f w)
  have ht : IsHighestWeightVector hL nL ψ (f w) := by
    refine ⟨fun h ↦ hw (hfi (h.trans f.map_zero.symm)), (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro H
      obtain ⟨T, rfl⟩ := jH.surjective H
      change ⁅C.compactCartanIntoLevi T, f w⁆ = ξ (jH.symm (jH T)) • f w
      have hT : e.symm (C.compactCartanIntoLevi T) = C.tangent T :=
        e.injective ((e.apply_symm_apply _).trans (C.compactLeviLieEquiv_tangent T).symm)
      calc
        _ = f (lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent T) w) :=
          (hfLie (C.compactCartanIntoLevi T)).trans
            (congrArg (fun t ↦ f (lieAction (B := B) (Fin τ.dim → ℂ) t w)) hT)
        _ = ξ T • f w := (congrArg f (hwt T)).trans (f.map_smul (ξ T) w)
        _ = _ := congrArg (fun H ↦ ξ H • f w) (jH.symm_apply_apply T).symm
    · intro x hx
      have hinc : Q.ambientPair.inclusion (e.symm x) = P.k.incl (x : K) :=
        (C.compactLeviLieEquiv_ambient (e.symm x)).symm.trans
          (congrArg (fun y : L ↦ P.k.incl (y : K)) (e.apply_symm_apply x))
      have hpos : Q.ambientPair.inclusion (e.symm x) ∈ (N₊).map P.k.incl := by
        rw [hinc]
        exact ⟨(x : K), hx, rfl⟩
      exact (hfLie x).trans ((congrArg f (hwp (e.symm x) hpos)).trans f.map_zero)
  have hDB (s : Set.powersetCard I r) (H : hL) :
      ⁅(H : L), DB s⁆ = aL s H • DB s := by
    obtain ⟨T, rfl⟩ := jH.surjective H
    let x := C.compactCartanIntoLevi T
    have hE : lieAction (B := B) (E r) (C.tangent T) (EB s) =
        (∑ i ∈ s.val, a i T) • EB s := by
      rw [show lieAction (B := B) (E r) (C.tangent T) =
        (LieCochain.exteriorAction (lieAction (B := B) Tq (C.tangent T)) r) from
        differential_exteriorPower (cT) (C.tangent T) r]
      exact LieCochain.exteriorAction_eigenbasis _ _ _ (fun i ↦
        C.transverseWeightBasis_of_noncompact b a hb i T) r s
    apply LinearMap.ext
    intro f
    change -(dM x f) (EB s) = (∑ i ∈ s.val, a i) T • f (EB s)
    rw [LinearMap.sum_apply]
    have hx : e.symm x = C.tangent T :=
      e.injective ((e.apply_symm_apply x).trans (C.compactLeviLieEquiv_tangent T).symm)
    have hM : dM x f = lieAction (B := B) (M r) (C.tangent T) f :=
      congrArg (fun t ↦ lieAction (B := B) (M r) t f) hx
    have he : lieAction (B := B) (M r) (C.tangent T) f (EB s) =
        -f (lieAction (B := B) (E r) (C.tangent T) (EB s)) :=
      finiteDual_differential (exteriorPowerComodule (cT) r) C.leviPoints
        (C.tangent T) f (EB s)
    calc
      _ = -(lieAction (B := B) (M r) (C.tangent T) f) (EB s) :=
        congrArg (fun φ : M r ↦ -φ (EB s)) hM
      _ = f (lieAction (B := B) (E r) (C.tangent T) (EB s)) :=
        (congrArg Neg.neg he).trans (neg_neg _)
      _ = _ := (congrArg f hE).trans (f.map_smul _ _)
  have hHighestComponent := exists_highest_component_of_tensor hL nL (jH D.positiveElement)
    C.compactLeviPositive_le_eigenspaces DB aL hDB ψ (f w) ht
  obtain ⟨s, u, hu⟩ := hHighestComponent
  let ν := ξ + ∑ i ∈ s.val, a i
  have hν (T : D.h) : dH (C.compactCartanIntoLevi T) u = ν T • u := by
    have h := (LieModule.mem_weightSpace _ _).mp hu.2.1 (jH T)
    change dH (C.compactCartanIntoLevi T) u =
      (ξ (jH.symm (jH T)) + (∑ i ∈ s.val, a i) (jH.symm (jH T))) • u at h
    simpa only [jH.symm_apply_apply, ν, LinearMap.add_apply] using h
  have hνp (x : L) (hx : (x : K) ∈ N₊) : dH x u = 0 := hu.2.2 x hx
  exact ⟨s, u, hu.1, hν, hνp⟩

set_option maxHeartbeats 6800000 in
/-- In a transverse degree below the determinant degree, the prescribed
compact Levi type has zero multiplicity in the tensor with compact
nilradical cohomology of a finite-dimensional coefficient of minimal
compact cost. -/
theorem compactNilradicalCohomology_no_exterior_map_offBoundary
    [FiniteDimensional ℂ Y.V]
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n r : ℕ) (μ γ ξ lambdaA : C.Weight)
    {v : Y.V} (hv : v ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (hmin : D.cost μ ≤ D.cost γ)
    (hoff : r < Q.noncompactRadicalDegree ∨
      ∀ w : ((J).cohomology n).V, w ≠ 0 →
        ((J).cohomology n).action
          ((Q.compactLeviTangentLieEquiv C.ambientPoints).symm
            (C.compactCartanIntoLevi C.compactGrading)) w ≠ γ C.compactGrading • w) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  dsimp only
  classical
  let _ := τ.action
  let _ := cM r
  let _ := ((J).cohomology n).coaction
  intro f
  by_contra hf
  obtain ⟨I, hI, b, a, hb⟩ := C.exists_noncompactRadicalWeightBasis
  letI := hI
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hExteriorHighest :=
    C.compactNilradicalCohomology_highestWeight_of_exterior_map Y n r ξ b a hb τ hτ f hf
  obtain ⟨s, u, hu, hν, hνp⟩ := hExteriorHighest
  let ν := ξ + ∑ i ∈ s.val, a i
  have hshift : μ = ν - (∑ i ∈ s.val, a i) + C.noncompactShift := by
    rw [hμ]
    dsimp only [ν]
    rw [add_sub_cancel_right]
  have hstrict : (Finset.univ \ s.val).Nonempty ∨ γ ≠ ν := by
    rcases hoff with hr | hNo
    · left
      have hr' : r < Fintype.card I := hr.trans_eq (Module.finrank_eq_card_basis b)
      by_contra! hz
      have he : s.val = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        by_contra hi
        exact Finset.notMem_empty i (hz ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      exact hr'.not_ge (by simpa only [he, Finset.card_univ] using s.property.le)
    · right
      intro he
      apply hNo u hu
      exact he ▸ hν C.compactGrading
  exact (not_lt_of_ge hmin) (C.compactNilradicalCohomology_exterior_cost_lt_of_distinct Y χ hχ
    n μ γ ν lambdaA hv hu hγ hvpos hν hνp hlambda hq b a hb s.val hstrict hshift)

theorem compactNilradicalCohomology_no_lowerExterior_map
    [FiniteDimensional ℂ Y.V]
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n r : ℕ) (hr : r < Q.noncompactRadicalDegree) (μ γ ξ lambdaA : C.Weight)
    {v : Y.V} (hv : v ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (hmin : D.cost μ ≤ D.cost γ) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  exact C.compactNilradicalCohomology_no_exterior_map_offBoundary Y χ hχ n r μ γ ξ lambdaA
    hv hγ hvpos τ hτ hμ hlambda hq hmin (Or.inl hr)


set_option maxHeartbeats 2700000 in
/-- A strictly greater grading excludes all mixed exterior terms.
At equal grading only the full determinant and the ambient highest weight
can contribute. -/
theorem compactNilradicalCohomology_no_exterior_map_of_grading_bound
    [FiniteDimensional ℂ Y.V]
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n r : ℕ) (μ γ ξ «λ» : C.Weight)
    {v : Y.V} (hv : v ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (hbound : (μ C.compactGrading).re < (γ C.compactGrading).re ∨
      ((μ C.compactGrading).re ≤ (γ C.compactGrading).re ∧
        (∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (μ (D.coroot α)).re) ∧
        (r < Q.noncompactRadicalDegree ∨
          ∀ w : ((J).cohomology n).V, w ≠ 0 →
            ((J).cohomology n).action
              ((Q.compactLeviTangentLieEquiv C.ambientPoints).symm
                (C.compactCartanIntoLevi C.compactGrading)) w ≠ γ C.compactGrading • w))) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  dsimp only
  classical
  let _ := τ.action
  let _ := cM r
  let _ := ((J).cohomology n).coaction
  intro f
  by_contra hn
  obtain ⟨I, hI, b, a, e, hb, he⟩ := C.exists_positiveRestrictedRootEquiv
  letI := hI
  let U := {i : I // 0 < (a i C.compactGrading).re}
  letI : LinearOrder U := LinearOrder.lift' (Fintype.equivFin U) (Fintype.equivFin U).injective
  obtain ⟨c, hc⟩ := C.exists_noncompactRadicalBasis_of_positiveBasis b a hb
  have hcwt (i : U) (H : D.h) :
      ⁅(C.includeCompact H : 𝔤), (((c i : Q.noncompactRadicalSubspace) : Q.u) : 𝔤)⁆ =
        a i.val H • (((c i : Q.noncompactRadicalSubspace) : Q.u) : 𝔤) := by
    rw [hc i]
    exact hb i.val H
  have hRestrictedHighest :=
    C.compactNilradicalCohomology_highestWeight_of_exterior_map Y n r ξ
      c (fun i : U ↦ a i.val) hcwt τ hτ f hn
  obtain ⟨t, z, hz, hκ, hκpos⟩ := hRestrictedHighest
  let κ := ξ + ∑ i ∈ t.val, a i.val
  let s := (Finset.univ \ t.val).map (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ I)
  have hs (i : I) (hi : i ∈ s) : 0 < (a i C.compactGrading).re := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hκμ : κ = μ - ∑ i ∈ s, a i := by
    have hsplit : (∑ i ∈ s, a i) + (∑ i ∈ t.val, a i.val) = C.noncompactShift := by
      rw [C.noncompactShift_eq_sum_of_weightBasis c (fun i : U ↦ a i.val) hcwt]
      rw [Finset.sum_map]
      exact Finset.sum_sdiff (Finset.subset_univ t.val)
    rw [hμ, ← hsplit]
    dsimp only [κ]
    abel
  let eL := Q.compactLeviTangentLieEquiv C.ambientPoints
  let act := ((J).cohomology n).action.comp eL.symm.toLieHom
  letI : FiniteDimensional ℂ ((J).cohomology n).V :=
    Q.finite_compactNilradicalCohomology_of_finite_coefficient
      C.ambientPoints C.leviPoints Y n
  have horbit :=
    C.compactNilradicalCohomology_highestWeight_orbit Y χ hχ n γ κ hv hz hγ hvpos hκ hκpos
  obtain ⟨⟨w, hw⟩, hcenter⟩ := horbit
  have hγdom := C.compactHighest_coroot_nonneg Y.action γ hv hγ hvpos
  obtain ⟨hle, heq⟩ := C.exteriorWeightWeylOrbit_re_grading_le_and_eq a e he s hs μ «λ» γ κ «hλ» hq hκμ
    hγdom (C.compactLeviHighest_coroot_nonneg act κ hz hκ hκpos) w hw hcenter
  rcases hbound with hgt | ⟨hge, hμdom, hoff⟩
  · exact hgt.not_ge hle
  obtain ⟨hs₀, hκ₀⟩ := heq hge
  rcases hoff with hr | hnz
  · have ht₀ : t.val = Finset.univ := by
      have he : Finset.univ \ t.val = ∅ := Finset.map_eq_empty.mp hs₀
      exact Finset.Subset.antisymm (Finset.subset_univ _)
        (Finset.sdiff_eq_empty_iff_subset.mp he)
    have hr' : Fintype.card U = Q.noncompactRadicalDegree :=
      (Module.finrank_eq_card_basis c).symm
    exact hr.ne ((ht₀ ▸ t.property).symm.trans (Finset.card_univ.trans hr'))
  · have hγμ : γ = κ := C.compactDominant_eq_of_shiftedWeylOrbit γ κ w hw hcenter hγdom
      (fun α hα ↦ by rw [hκ₀]; exact hμdom α hα)
    exact hnz z hz (hγμ.symm ▸ hκ C.compactGrading)


/-- A strict grading gap excludes the prescribed Levi type in every
mixed exterior term. -/
theorem compactNilradicalCohomology_no_exterior_map_of_grading_gt
    [FiniteDimensional ℂ Y.V]
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n r : ℕ) (μ γ ξ «λ» : C.Weight)
    {v : Y.V} (hv : v ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (hgt : (μ C.compactGrading).re < (γ C.compactGrading).re) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  exact C.compactNilradicalCohomology_no_exterior_map_of_grading_bound Y χ hχ n r
    μ γ ξ «λ» hv hγ hvpos τ hτ hμ «hλ» hq (Or.inl hgt)

end ClassicalFPP.BottomLayerCartan
